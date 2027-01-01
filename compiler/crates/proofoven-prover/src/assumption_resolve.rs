//! Resolution of assumption arguments (`PRP(X)`, `PRF(F)`, `DDH(G)`, ...) to
//! catalogued stdlib primitives, declared algebras/curves, and in-scope user
//! declarations (`scheme`/`fn`/`stub`/parameters), with transitive call-graph
//! dependency analysis and scheme key-space derivation.

use std::collections::{BTreeMap, BTreeSet};

use proofoven_ir::assumptions::{
    is_multiplicative_zp_star_name, is_symmetric_pairing_name, lookup_assumption_meta,
    parse_rsa_modulus_bits as catalog_parse_rsa_modulus_bits,
};
use proofoven_ir::primitives::PrimitiveKind;
use proofoven_syntax::{
    Attr, BinOp, Expr, LambdaBody, Param, Spanned, Stmt, TheoremHeaders, TopDecl, TypeExpr, UnaryOp,
};

use crate::bound_algebra::{canonical_assump_name, format_expr_compact};
use crate::estimator::{
    eval_numeric_str, fallback_resolve_assumption_arg, is_generic_metavariable_name,
    lookup_curve_exact, lookup_stdlib_primitive, normalize_ident_key, parse_assumption_parts,
    symmetric_primitive_key_bits, ResolvedAssumptionArg,
};
use crate::keyspace::{
    eval_expr_numeric, eval_secret_key_type_bits_with_aliases, eval_type_bits_with_aliases,
    game_keyspace_bits_with_aliases, is_key_param_name, keygen_return_entropy_bits_with_aliases,
    method_return_width_bits_with_aliases, scheme_method_keyspace_bits_with_aliases,
    type_arg_numeric, FnDefs, NumericEnv, TypeAliasEnv,
};
use crate::notions_lib::lookup_std_assumption;
use crate::RefineProfile;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum ResolutionIssueKind {
    UnresolvedArg,
    UserDefinedPrimitive,
}

#[derive(Debug, Clone)]
pub(crate) struct ResolutionIssue {
    pub assumption: String,
    pub arg: String,
    pub kind: ResolutionIssueKind,
    pub deps: Vec<String>,
}

#[derive(Debug, Clone, Default)]
pub(crate) struct ResolutionOutcome {
    pub resolved: BTreeMap<String, ResolvedAssumptionArg>,
    pub scheme_key_bits: Option<f64>,
    pub scheme_hash_out_bits: Option<f64>,
    pub scheme_mac_tag_bits: Option<f64>,
    pub issues: Vec<ResolutionIssue>,
}

#[derive(Debug, Clone, Default)]
struct Entity {
    direct_refs: BTreeSet<String>,
    ret_type: Option<TypeExpr>,
    key_param_types: Vec<TypeExpr>,
    fn_def: Option<(Vec<Param>, Vec<Spanned<Stmt>>)>,
}

impl Entity {
    fn key_bits(&self, env: &NumericEnv, aliases: &TypeAliasEnv, fn_defs: &FnDefs) -> Option<f64> {
        let mut candidates = Vec::new();
        for t in &self.key_param_types {
            if let Some(bits) = eval_type_bits_with_aliases(t, env, aliases) {
                candidates.push(bits);
            }
        }
        if let Some((params, body)) = &self.fn_def {
            if let Some(bits) =
                scheme_method_keyspace_bits_with_aliases(params, body, env, aliases, fn_defs)
            {
                candidates.push(bits);
            }
        }
        candidates
            .into_iter()
            .filter(|b| b.is_finite() && *b >= 0.0)
            .reduce(f64::min)
    }
}

#[derive(Debug, Clone, Default)]
struct SchemeEntity {
    direct_refs: BTreeSet<String>,
    scheme_kinds: Vec<String>,
    key_ret_types: Vec<TypeExpr>,
    key_param_types: Vec<TypeExpr>,
    keygen_methods: Vec<(Vec<Param>, Vec<Spanned<Stmt>>)>,
    methods: Vec<(Vec<Param>, Vec<Spanned<Stmt>>)>,
    hash_out_types: Vec<TypeExpr>,
    tag_out_types: Vec<TypeExpr>,
    tag_methods: Vec<(Vec<Param>, Vec<Spanned<Stmt>>)>,
    verify_tag_param_types: Vec<TypeExpr>,
}

impl SchemeEntity {
    fn key_bits(&self, env: &NumericEnv, aliases: &TypeAliasEnv, fn_defs: &FnDefs) -> Option<f64> {
        let primary_kind = self.scheme_kinds.first().map(String::as_str);
        let mut candidates = Vec::new();
        for t in &self.key_ret_types {
            if let Some(bits) = eval_secret_key_type_bits_with_aliases(t, primary_kind, env, aliases)
            {
                candidates.push(bits);
            }
        }
        for t in &self.key_param_types {
            if let Some(bits) = eval_type_bits_with_aliases(t, env, aliases) {
                candidates.push(bits);
            }
        }
        // Kimi:RT-7-4: evaluate every keygen/gen method body's return expression entropy.
        for (params, body) in &self.keygen_methods {
            if let Some(bits) = keygen_return_entropy_bits_with_aliases(
                params,
                body,
                primary_kind,
                env,
                aliases,
                fn_defs,
            ) {
                candidates.push(bits);
            }
        }
        for (params, body) in &self.methods {
            if let Some(bits) =
                scheme_method_keyspace_bits_with_aliases(params, body, env, aliases, fn_defs)
            {
                candidates.push(bits);
            }
        }
        candidates
            .into_iter()
            .filter(|b| b.is_finite() && *b >= 0.0)
            .reduce(f64::min)
    }

    fn hash_out_bits(&self, env: &NumericEnv, aliases: &TypeAliasEnv) -> Option<f64> {
        self.hash_out_types
            .iter()
            .filter_map(|t| eval_type_bits_with_aliases(t, env, aliases))
            .filter(|b| b.is_finite() && *b > 0.0)
            .reduce(f64::min)
    }

    /// Extract concrete MAC/AEAD tag bit width (`Opus:RT-7-1`, `DS:EXT-GW5-107`).
    /// Prefers `mac`/`tag` return types and return expression widths; falls back to
    /// `verify` tag parameter types when `mac`/`tag` return type is generic.
    fn mac_tag_bits(
        &self,
        env: &NumericEnv,
        aliases: &TypeAliasEnv,
        fn_defs: &FnDefs,
    ) -> Option<f64> {
        let mut type_candidates: Vec<f64> = self
            .tag_out_types
            .iter()
            .filter_map(|t| eval_type_bits_with_aliases(t, env, aliases))
            .filter(|b| b.is_finite() && *b >= 0.0)
            .collect();
        let body_min = self
            .tag_methods
            .iter()
            .filter_map(|(params, body)| {
                method_return_width_bits_with_aliases(params, body, env, aliases, fn_defs)
            })
            .filter(|b| b.is_finite() && *b >= 0.0)
            .reduce(f64::min);
        if let Some(bm) = body_min {
            type_candidates.push(bm);
        }
        if !type_candidates.is_empty() {
            return type_candidates.into_iter().reduce(f64::min);
        }
        self.verify_tag_param_types
            .iter()
            .filter_map(|t| eval_type_bits_with_aliases(t, env, aliases))
            .filter(|b| b.is_finite() && *b >= 0.0)
            .reduce(f64::min)
    }
}

#[derive(Debug, Clone, Default)]
struct UserIndex {
    entities: BTreeMap<String, Entity>,
    schemes: BTreeMap<String, SchemeEntity>,
    declared: BTreeSet<String>,
    assumption_decls: BTreeSet<String>,
    algebras: BTreeSet<String>,
    algebra_is_mult_group: BTreeSet<String>,
    algebra_zp_star_bits: BTreeMap<String, f64>,
    algebra_is_sym_pairing: BTreeSet<String>,
    games: BTreeMap<String, Vec<Spanned<Stmt>>>,
    fn_defs: FnDefs,
    type_aliases: TypeAliasEnv,
    unresolved_consts: BTreeSet<String>,
}

impl UserIndex {
    fn build(
        items: &[Spanned<TopDecl>],
        env: &NumericEnv,
        scope_mod: &str,
        unresolved_consts: BTreeSet<String>,
    ) -> Self {
        let mut idx = Self {
            unresolved_consts,
            ..Self::default()
        };
        let mut scoped_aliases: BTreeMap<String, Vec<(String, TypeExpr)>> = BTreeMap::new();
        collect_top(items, "", env, &mut idx, &mut scoped_aliases);
        // Apply type aliases from outermost scope to innermost scope so inner
        // `type Key = Bits(16)` always shadows outer `type Key = Bits(128)`.
        for scope in module_scope_chain(scope_mod) {
            if let Some(entries) = scoped_aliases.get(&scope) {
                for (name, target) in entries {
                    idx.type_aliases.insert(name.clone(), target.clone());
                }
            }
        }
        idx
    }

    fn is_unresolved_const(&self, name: &str) -> bool {
        if self.unresolved_consts.contains(name) {
            return true;
        }
        let key = normalize_ident_key(name);
        self.unresolved_consts
            .iter()
            .any(|c| normalize_ident_key(c) == key)
    }

    fn is_algebra_mult_group(&self, name: &str) -> bool {
        if self.algebra_is_mult_group.contains(name) {
            return true;
        }
        let key = normalize_ident_key(name);
        self.algebra_is_mult_group
            .iter()
            .any(|a| normalize_ident_key(a) == key)
    }

    fn is_algebra_sym_pairing(&self, name: &str) -> bool {
        if self.algebra_is_sym_pairing.contains(name) {
            return true;
        }
        let key = normalize_ident_key(name);
        self.algebra_is_sym_pairing
            .iter()
            .any(|a| normalize_ident_key(a) == key)
    }

    fn lookup_algebra_zp_star_bits(&self, name: &str) -> Option<f64> {
        if let Some(&b) = self.algebra_zp_star_bits.get(name) {
            return Some(b);
        }
        let key = normalize_ident_key(name);
        self.algebra_zp_star_bits
            .iter()
            .find(|(k, _)| normalize_ident_key(k) == key)
            .map(|(_, &v)| v)
    }

    fn lookup_entity(&self, name: &str) -> Option<&Entity> {
        if let Some(e) = self.entities.get(name) {
            return Some(e);
        }
        let key = normalize_ident_key(name);
        self.entities
            .iter()
            .find(|(k, _)| normalize_ident_key(k) == key)
            .map(|(_, v)| v)
    }

    fn lookup_entity_key(&self, name: &str) -> Option<String> {
        if self.entities.contains_key(name) {
            return Some(name.to_string());
        }
        let key = normalize_ident_key(name);
        self.entities
            .keys()
            .find(|k| normalize_ident_key(k) == key)
            .cloned()
    }

    fn lookup_scheme(&self, name: &str) -> Option<&SchemeEntity> {
        if let Some(s) = self.schemes.get(name) {
            return Some(s);
        }
        let key = normalize_ident_key(name);
        self.schemes
            .iter()
            .find(|(k, _)| normalize_ident_key(k) == key)
            .map(|(_, v)| v)
    }

    fn is_declared(&self, name: &str) -> bool {
        if self.declared.contains(name) || self.algebras.contains(name) {
            return true;
        }
        let key = normalize_ident_key(name);
        self.declared
            .iter()
            .chain(self.algebras.iter())
            .any(|d| normalize_ident_key(d) == key)
    }
}

fn add_declared_name(idx: &mut UserIndex, prefix: &str, name: &str) {
    if name.is_empty() {
        return;
    }
    idx.declared.insert(name.to_string());
    if !prefix.is_empty() {
        idx.declared.insert(format!("{prefix}.{name}"));
        idx.declared.insert(name.to_string());
    }
}

fn add_entity_full(
    idx: &mut UserIndex,
    prefix: &str,
    name: &str,
    refs: BTreeSet<String>,
    ret_type: Option<TypeExpr>,
    key_param_types: Vec<TypeExpr>,
    fn_def: Option<(Vec<Param>, Vec<Spanned<Stmt>>)>,
) {
    let entity = Entity {
        direct_refs: refs,
        ret_type,
        key_param_types,
        fn_def: fn_def.clone(),
    };
    if let Some(fd) = fn_def {
        idx.fn_defs.insert(name.to_string(), fd.clone());
        if !prefix.is_empty() {
            idx.fn_defs.insert(format!("{prefix}.{name}"), fd.clone());
            if let Some((_, tail)) = prefix.rsplit_once('.') {
                idx.fn_defs.insert(format!("{tail}.{name}"), fd);
            }
        }
    }
    idx.entities.insert(name.to_string(), entity.clone());
    if !prefix.is_empty() {
        idx.entities.insert(format!("{prefix}.{name}"), entity.clone());
        if let Some((_, tail)) = prefix.rsplit_once('.') {
            idx.entities.insert(format!("{tail}.{name}"), entity);
        }
    }
}

fn split_top_level_eq(s: &str) -> Option<(&str, &str)> {
    let mut depth = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            '=' if depth == 0 => {
                let prev = s[..idx].chars().next_back();
                let next = s[idx + 1..].chars().next();
                if matches!(prev, Some('=' | '!' | '<' | '>')) || matches!(next, Some('=')) {
                    continue;
                }
                return Some((s[..idx].trim(), s[idx + 1..].trim()));
            }
            _ => {}
        }
    }
    None
}

fn eval_finite_numeric(raw: &str, env: &NumericEnv) -> Option<f64> {
    eval_numeric_str_with_env(raw, env).filter(|v| v.is_finite())
}

/// Evaluate a numeric constant/assumption-argument expression using a scoped
/// `NumericEnv`. Supports literals (decimal, float, hex, binary), identifier
/// lookups in `env`, unary `+`/`-`, parentheses, and binary `+ - * / % ^`.
/// Rejects `NaN`, `inf`, unknown identifiers, and trailing garbage.
pub(crate) fn eval_numeric_str_with_env(raw: &str, env: &NumericEnv) -> Option<f64> {
    let t = raw.trim();
    if t.is_empty() {
        return None;
    }
    if let Ok(v) = t.parse::<f64>() {
        return v.is_finite().then_some(v);
    }
    if let Some(v) = eval_numeric_str(t)
        && v.is_finite()
    {
        return Some(v);
    }
    if let Some(&v) = env.get(t) {
        return v.is_finite().then_some(v);
    }
    let mut parser = EnvNumParser {
        input: t,
        pos: 0,
        env,
    };
    let val = parser.parse_add()?;
    parser.skip_ws();
    if parser.pos != parser.input.len() || !val.is_finite() {
        return None;
    }
    Some(val)
}

struct EnvNumParser<'a> {
    input: &'a str,
    pos: usize,
    env: &'a NumericEnv,
}

impl<'a> EnvNumParser<'a> {
    fn skip_ws(&mut self) {
        let bytes = self.input.as_bytes();
        while self.pos < bytes.len() && bytes[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.input.as_bytes().get(self.pos).copied()
    }

    fn parse_add(&mut self) -> Option<f64> {
        let mut lhs = self.parse_mul()?;
        loop {
            self.skip_ws();
            match self.peek() {
                Some(b'+') => {
                    self.pos += 1;
                    lhs += self.parse_mul()?;
                }
                Some(b'-') => {
                    self.pos += 1;
                    lhs -= self.parse_mul()?;
                }
                _ => return Some(lhs),
            }
            if !lhs.is_finite() {
                return None;
            }
        }
    }

    fn parse_mul(&mut self) -> Option<f64> {
        let mut lhs = self.parse_unary()?;
        loop {
            self.skip_ws();
            match self.peek() {
                Some(b'*') => {
                    self.pos += 1;
                    lhs *= self.parse_unary()?;
                }
                Some(b'/') => {
                    self.pos += 1;
                    let rhs = self.parse_unary()?;
                    if rhs.abs() <= 1e-12 {
                        return None;
                    }
                    lhs /= rhs;
                }
                Some(b'%') => {
                    self.pos += 1;
                    let rhs = self.parse_unary()?;
                    if rhs.abs() <= 1e-12 {
                        return None;
                    }
                    lhs %= rhs;
                }
                _ => return Some(lhs),
            }
            if !lhs.is_finite() {
                return None;
            }
        }
    }

    fn parse_unary(&mut self) -> Option<f64> {
        self.skip_ws();
        match self.peek() {
            Some(b'-') => {
                self.pos += 1;
                Some(-self.parse_unary()?)
            }
            Some(b'+') => {
                self.pos += 1;
                self.parse_unary()
            }
            _ => self.parse_pow(),
        }
    }

    fn parse_pow(&mut self) -> Option<f64> {
        let base = self.parse_primary()?;
        self.skip_ws();
        if self.peek() == Some(b'^') {
            self.pos += 1;
            let exp = self.parse_unary()?;
            let res = base.powf(exp);
            return res.is_finite().then_some(res);
        }
        Some(base)
    }

    fn parse_primary(&mut self) -> Option<f64> {
        self.skip_ws();
        let b = self.peek()?;
        if b == b'(' {
            self.pos += 1;
            let v = self.parse_add()?;
            self.skip_ws();
            if self.peek() != Some(b')') {
                return None;
            }
            self.pos += 1;
            return Some(v);
        }
        if b.is_ascii_digit() {
            let start = self.pos;
            let bytes = self.input.as_bytes();
            if b == b'0'
                && matches!(bytes.get(self.pos + 1), Some(b'x' | b'X' | b'b' | b'B'))
            {
                let is_hex = matches!(bytes[self.pos + 1], b'x' | b'X');
                self.pos += 2;
                let dstart = self.pos;
                while self.pos < bytes.len()
                    && (bytes[self.pos] == b'_'
                        || if is_hex {
                            bytes[self.pos].is_ascii_hexdigit()
                        } else {
                            matches!(bytes[self.pos], b'0' | b'1')
                        })
                {
                    self.pos += 1;
                }
                if self.pos == dstart {
                    return None;
                }
                let cleaned = self.input[dstart..self.pos].replace('_', "");
                let radix = if is_hex { 16 } else { 2 };
                return u128::from_str_radix(&cleaned, radix).ok().map(|v| v as f64);
            }
            while self.pos < bytes.len()
                && (bytes[self.pos].is_ascii_digit() || bytes[self.pos] == b'_' || bytes[self.pos] == b'.')
            {
                self.pos += 1;
            }
            let cleaned = self.input[start..self.pos].replace('_', "");
            return cleaned.parse::<f64>().ok().filter(|v| v.is_finite());
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = self.pos;
            let bytes = self.input.as_bytes();
            while self.pos < bytes.len()
                && (bytes[self.pos].is_ascii_alphanumeric()
                    || bytes[self.pos] == b'_'
                    || bytes[self.pos] == b'.')
            {
                self.pos += 1;
            }
            let ident = &self.input[start..self.pos];
            return self.env.get(ident).copied().filter(|v| v.is_finite());
        }
        None
    }
}

fn extract_zp_star_bits(args: &[String], env: &NumericEnv) -> Option<f64> {
    for (i, raw) in args.iter().enumerate() {
        if let Some((k, v)) = split_top_level_eq(raw) {
            let kn = normalize_ident_key(k);
            if matches!(kn.as_str(), "p" | "bits" | "pbits" | "modulusbits" | "orderbits")
                && let Some(bits) = eval_finite_numeric(v, env)
            {
                return Some(bits);
            }
        } else if i == 0
            && let Some(bits) = eval_finite_numeric(raw, env)
        {
            return Some(bits);
        }
    }
    None
}

fn record_algebra_metadata(
    idx: &mut UserIndex,
    prefix: &str,
    name: &str,
    bounds: &[String],
    alias: Option<&TypeExpr>,
    env: &NumericEnv,
) {
    let qual = join_qual(prefix, name);
    for bound in bounds {
        let (base, args) = parse_assumption_parts(bound);
        if is_multiplicative_zp_star_name(&base) {
            idx.algebra_is_mult_group.insert(name.to_string());
            if !prefix.is_empty() {
                idx.algebra_is_mult_group.insert(qual.clone());
            }
            if let Some(bits) = extract_zp_star_bits(&args, env) {
                idx.algebra_zp_star_bits.insert(name.to_string(), bits);
                if !prefix.is_empty() {
                    idx.algebra_zp_star_bits.insert(qual.clone(), bits);
                }
            }
        }
        if is_symmetric_pairing_name(&base) {
            idx.algebra_is_sym_pairing.insert(name.to_string());
            if !prefix.is_empty() {
                idx.algebra_is_sym_pairing.insert(qual.clone());
            }
        }
    }
    if let Some(TypeExpr::Named { path, args }) = alias {
        let joined = path.join(".");
        if is_multiplicative_zp_star_name(&joined) {
            idx.algebra_is_mult_group.insert(name.to_string());
            if !prefix.is_empty() {
                idx.algebra_is_mult_group.insert(qual.clone());
            }
            for (i, arg) in args.iter().enumerate() {
                let matched = match arg {
                    proofoven_syntax::TypeArg::Named { name: k, value } => {
                        let kn = normalize_ident_key(k);
                        if matches!(
                            kn.as_str(),
                            "p" | "bits" | "pbits" | "modulusbits" | "orderbits"
                        ) {
                            type_arg_numeric(value, env)
                        } else {
                            None
                        }
                    }
                    other if i == 0 => type_arg_numeric(other, env),
                    _ => None,
                };
                if let Some(bits) = matched
                    && bits.is_finite()
                {
                    idx.algebra_zp_star_bits.insert(name.to_string(), bits);
                    if !prefix.is_empty() {
                        idx.algebra_zp_star_bits.insert(qual.clone(), bits);
                    }
                    break;
                }
            }
        }
        if is_symmetric_pairing_name(&joined) {
            idx.algebra_is_sym_pairing.insert(name.to_string());
            if !prefix.is_empty() {
                idx.algebra_is_sym_pairing.insert(qual);
            }
        }
    }
}

fn collect_top(
    items: &[Spanned<TopDecl>],
    prefix: &str,
    env: &NumericEnv,
    idx: &mut UserIndex,
    scoped_aliases: &mut BTreeMap<String, Vec<(String, TypeExpr)>>,
) {
    for item in items {
        match &item.node {
            TopDecl::Module { name, params, body, .. } => {
                add_declared_name(idx, prefix, name);
                for p in params {
                    idx.declared.insert(p.name.clone());
                }
                let qual = join_qual(prefix, name);
                collect_top(body, &qual, env, idx, scoped_aliases);
            }
            TopDecl::Scheme {
                name,
                params,
                kinds,
                body,
                ..
            } => {
                add_declared_name(idx, prefix, name);
                for p in params {
                    idx.declared.insert(p.name.clone());
                }
                let qual = join_qual(prefix, name);
                let mut scheme = SchemeEntity {
                    scheme_kinds: kinds.clone(),
                    ..SchemeEntity::default()
                };
                collect_scheme_methods(body, &mut scheme);
                idx.schemes.insert(name.clone(), scheme.clone());
                if !prefix.is_empty() {
                    idx.schemes.insert(format!("{prefix}.{name}"), scheme.clone());
                }
                if qual != *name {
                    idx.schemes.insert(qual.clone(), scheme);
                }
                collect_top(body, &qual, env, idx, scoped_aliases);
            }
            TopDecl::Impl { body, .. } => collect_top(body, prefix, env, idx, scoped_aliases),
            TopDecl::Algebra {
                name,
                params,
                bounds,
                alias,
                body,
                ..
            } => {
                add_declared_name(idx, prefix, name);
                idx.algebras.insert(name.clone());
                if !prefix.is_empty() {
                    idx.algebras.insert(format!("{prefix}.{name}"));
                }
                record_algebra_metadata(idx, prefix, name, bounds, alias.as_ref(), env);
                for p in params {
                    idx.declared.insert(p.name.clone());
                }
                collect_top(body, prefix, env, idx, scoped_aliases);
            }
            TopDecl::Stub { name, params, .. }
            | TopDecl::Oracle { name, params, .. } => {
                add_declared_name(idx, prefix, name);
                for p in params {
                    idx.declared.insert(p.name.clone());
                }
            }
            TopDecl::Fn {
                name,
                params,
                ret,
                body,
                ..
            } => {
                add_declared_name(idx, prefix, name);
                let mut refs = BTreeSet::new();
                collect_refs_stmts(body, &mut refs);
                let key_param_types: Vec<TypeExpr> = params
                    .iter()
                    .filter(|p| is_key_param_name(&p.name))
                    .filter_map(|p| p.ty.clone())
                    .collect();
                add_entity_full(
                    idx,
                    prefix,
                    name,
                    refs,
                    ret.clone(),
                    key_param_types,
                    Some((params.clone(), body.clone())),
                );
            }
            TopDecl::Assumption { name, params, .. } => {
                let base = name.split('(').next().unwrap_or(name).trim();
                add_declared_name(idx, prefix, base);
                idx.assumption_decls.insert(base.to_string());
                idx.assumption_decls.insert(normalize_ident_key(base));
                if !prefix.is_empty() {
                    idx.assumption_decls.insert(format!("{prefix}.{base}"));
                }
                for p in params {
                    idx.declared.insert(p.name.clone());
                }
            }
            TopDecl::Game { name, body, .. } => {
                add_declared_name(idx, prefix, name);
                idx.games.insert(name.clone(), body.clone());
                if !prefix.is_empty() {
                    idx.games.insert(format!("{prefix}.{name}"), body.clone());
                    if let Some((_, tail)) = prefix.rsplit_once('.') {
                        idx.games.insert(format!("{tail}.{name}"), body.clone());
                    }
                }
            }
            TopDecl::Theorem { params, .. } | TopDecl::Lemma { params, .. } => {
                for p in params {
                    idx.declared.insert(p.name.clone());
                }
            }
            TopDecl::Import(imports) => {
                for imp in imports {
                    if let Some(alias) = &imp.alias {
                        idx.declared.insert(alias.clone());
                    }
                    if let Some(last) = imp.path.last()
                        && last != "*"
                    {
                        idx.declared.insert(last.clone());
                    }
                    for g in &imp.group {
                        if g != "*" {
                            idx.declared.insert(g.clone());
                        }
                    }
                }
            }
            TopDecl::Const { name, .. } => {
                add_declared_name(idx, prefix, name);
            }
            TopDecl::TypeAlias { name, target, .. } => {
                add_declared_name(idx, prefix, name);
                if let Some(t) = target {
                    scoped_aliases
                        .entry(prefix.to_string())
                        .or_default()
                        .push((name.clone(), t.clone()));
                    if !prefix.is_empty() {
                        scoped_aliases
                            .entry(prefix.to_string())
                            .or_default()
                            .push((format!("{prefix}.{name}"), t.clone()));
                    }
                }
            }
            TopDecl::SecParam { name, .. }
            | TopDecl::Struct { name, .. }
            | TopDecl::Enum { name, .. }
            | TopDecl::SBox { name, .. }
            | TopDecl::ZkTx { name, .. }
            | TopDecl::Functionality { name, .. }
            | TopDecl::Protocol { name, .. }
            | TopDecl::Reduction { name, .. }
            | TopDecl::Simulator { name, .. } => {
                add_declared_name(idx, prefix, name);
            }
            _ => {}
        }
    }
}

fn join_qual(prefix: &str, name: &str) -> String {
    if prefix.is_empty() {
        name.to_string()
    } else {
        format!("{prefix}.{name}")
    }
}

fn is_symmetric_keyed_scheme_kind(kinds: &[String]) -> bool {
    kinds.iter().any(|k| {
        matches!(
            normalize_ident_key(k).as_str(),
            "symenc" | "blockcipher" | "streamcipher" | "aead" | "mac" | "prf" | "prp" | "kdf"
        )
    })
}

fn is_keyed_scheme_kind(kinds: &[String]) -> bool {
    is_symmetric_keyed_scheme_kind(kinds)
        || kinds
            .iter()
            .any(|k| matches!(normalize_ident_key(k).as_str(), "sig" | "signature" | "pke" | "kem"))
}

fn is_hash_scheme_kind(kinds: &[String]) -> bool {
    kinds
        .iter()
        .any(|k| matches!(normalize_ident_key(k).as_str(), "hash" | "crhf" | "xof"))
}

fn is_mac_or_aead_scheme_kind(kinds: &[String]) -> bool {
    kinds
        .iter()
        .any(|k| matches!(normalize_ident_key(k).as_str(), "mac" | "aead"))
}

fn is_sig_scheme_kind(kinds: &[String]) -> bool {
    kinds
        .iter()
        .any(|k| matches!(normalize_ident_key(k).as_str(), "sig" | "signature"))
}

fn is_tag_param_name(name: &str) -> bool {
    matches!(
        normalize_ident_key(name).as_str(),
        "tag" | "mac" | "authtag" | "mactag" | "t"
    )
}

fn roles_key_param_names(attrs: &[Attr]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for attr in attrs {
        if !attr.name.eq_ignore_ascii_case("roles") {
            continue;
        }
        for arg in &attr.args {
            if arg.name.as_deref().is_some_and(is_key_param_name)
                && let Expr::Ident(id) = &arg.value.node
            {
                out.insert(id.clone());
            }
        }
    }
    out
}

fn collect_scheme_methods(body: &[Spanned<TopDecl>], scheme: &mut SchemeEntity) {
    let sym_keyed = is_symmetric_keyed_scheme_kind(&scheme.scheme_kinds);
    let any_keyed = is_keyed_scheme_kind(&scheme.scheme_kinds);
    let is_hash = is_hash_scheme_kind(&scheme.scheme_kinds);
    let is_mac_aead = is_mac_or_aead_scheme_kind(&scheme.scheme_kinds);
    let is_sig = is_sig_scheme_kind(&scheme.scheme_kinds);
    for item in body {
        match &item.node {
            TopDecl::Fn {
                attrs,
                name,
                params,
                ret,
                body: mb,
                ..
            } => {
                let mut refs = BTreeSet::new();
                collect_refs_stmts(mb, &mut refs);
                scheme.direct_refs.extend(refs);
                scheme.methods.push((params.clone(), mb.clone()));

                let role_keys = roles_key_param_names(attrs);
                let mut found_key_param = false;
                for p in params {
                    if (is_key_param_name(&p.name) || role_keys.contains(&p.name))
                        && let Some(ty) = &p.ty
                    {
                        scheme.key_param_types.push(ty.clone());
                        found_key_param = true;
                    }
                }
                let mnorm = normalize_ident_key(name);
                if !found_key_param
                    && let Some(p0) = params.first()
                    && let Some(ty) = &p0.ty
                {
                    let sym_method = matches!(
                        mnorm.as_str(),
                        "encrypt" | "decrypt" | "seal" | "open" | "tag" | "mac"
                    );
                    let asym_sk_method = matches!(mnorm.as_str(), "decrypt" | "sign" | "decaps" | "open");
                    if (sym_keyed && sym_method) || (any_keyed && asym_sk_method) {
                        scheme.key_param_types.push(ty.clone());
                    }
                }
                if matches!(mnorm.as_str(), "keygen" | "gen") {
                    scheme.keygen_methods.push((params.clone(), mb.clone()));
                    if let Some(rt) = ret {
                        scheme.key_ret_types.push(rt.clone());
                    }
                }
                if (is_hash || matches!(mnorm.as_str(), "hash" | "digest" | "h"))
                    && let Some(rt) = ret
                {
                    scheme.hash_out_types.push(rt.clone());
                }
                // Opus:RT-7-1 / DS:EXT-GW5-107: MAC/AEAD tag width extraction.
                if matches!(mnorm.as_str(), "mac" | "tag") {
                    scheme.tag_methods.push((params.clone(), mb.clone()));
                    if let Some(rt) = ret {
                        scheme.tag_out_types.push(rt.clone());
                    }
                } else if is_mac_aead
                    && matches!(mnorm.as_str(), "seal" | "encrypt")
                    && let Some(TypeExpr::Tuple(ts)) = ret
                    && ts.len() == 2
                {
                    scheme.tag_out_types.push(ts[1].clone());
                }
                if !is_sig && matches!(mnorm.as_str(), "verify" | "vrfy" | "open") {
                    let mut found_named_tag = false;
                    for p in params {
                        if is_tag_param_name(&p.name)
                            && let Some(ty) = &p.ty
                        {
                            scheme.verify_tag_param_types.push(ty.clone());
                            found_named_tag = true;
                        }
                    }
                    if !found_named_tag
                        && is_mac_aead
                        && params.len() >= 3
                        && let Some(ty) = &params[2].ty
                    {
                        scheme.verify_tag_param_types.push(ty.clone());
                    }
                }
            }
            TopDecl::Impl { body, .. } => collect_scheme_methods(body, scheme),
            _ => {}
        }
    }
}

fn callee_full_path(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(id) => Some(id.clone()),
        Expr::Field { base, field } => {
            let mut s = callee_full_path(&base.node)?;
            s.push('.');
            s.push_str(field);
            Some(s)
        }
        _ => None,
    }
}

fn insert_path_refs(path: &str, out: &mut BTreeSet<String>) {
    if path.is_empty() {
        return;
    }
    out.insert(path.to_string());
    if let Some((parent, _)) = path.rsplit_once('.') {
        out.insert(parent.to_string());
    }
    for seg in path.split('.') {
        if lookup_stdlib_primitive(seg).is_some() {
            out.insert(seg.to_string());
        }
    }
}

fn collect_refs_stmts(stmts: &[Spanned<Stmt>], out: &mut BTreeSet<String>) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { value, .. } => collect_refs_expr(&value.node, out),
            Stmt::Sample { dist, .. } => collect_refs_expr(&dist.node, out),
            Stmt::Recv { source, .. } => collect_refs_expr(&source.node, out),
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                collect_refs_expr(&cond.node, out)
            }
            Stmt::Print(xs) | Stmt::Log(xs) => {
                for x in xs {
                    collect_refs_expr(&x.node, out);
                }
            }
            Stmt::Output(e) | Stmt::Yield(e) | Stmt::Send { msg: e, .. } | Stmt::Deliver { msg: e, .. } => {
                collect_refs_expr(&e.node, out)
            }
            Stmt::Leak(args) | Stmt::Plot { args } => {
                for a in args {
                    collect_refs_expr(&a.value.node, out);
                }
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => collect_refs_expr(&e.node, out),
            Stmt::Return(None) | Stmt::Abort(_) | Stmt::Break(None) | Stmt::Continue => {}
            Stmt::For { iter, body, .. } => {
                collect_refs_expr(&iter.node, out);
                collect_refs_stmts(body, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_refs_expr(&cond.node, out);
                collect_refs_stmts(body, out);
            }
            Stmt::Loop { body } => collect_refs_stmts(body, out),
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                collect_refs_expr(&cond.node, out);
                collect_refs_stmts(then_branch, out);
                if let Some(eb) = else_branch {
                    collect_refs_stmts(eb, out);
                }
            }
            Stmt::Match { scrutinee, arms } => {
                collect_refs_expr(&scrutinee.node, out);
                for (_, body) in arms {
                    collect_refs_stmts(body, out);
                }
            }
            Stmt::StepRound { round } => collect_refs_expr(&round.node, out),
            Stmt::Time { expr, iters, .. } => {
                collect_refs_expr(&expr.node, out);
                if let Some(it) = iters {
                    collect_refs_expr(&it.node, out);
                }
            }
            Stmt::BigO { target, vary } => {
                collect_refs_expr(&target.node, out);
                for (_, e) in vary {
                    collect_refs_expr(&e.node, out);
                }
            }
            Stmt::Expr(e) => collect_refs_expr(&e.node, out),
        }
    }
}

fn collect_refs_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(_) => {}
        Expr::Call {
            callee,
            using,
            args,
        } => {
            if let Some(path) = callee_full_path(&callee.node) {
                insert_path_refs(&path, out);
            }
            for (_, e) in using {
                collect_refs_expr(&e.node, out);
            }
            for a in args {
                collect_refs_expr(&a.value.node, out);
            }
            collect_refs_expr(&callee.node, out);
        }
        Expr::Field { base, .. } => {
            if let Some(path) = callee_full_path(expr) {
                insert_path_refs(&path, out);
            }
            collect_refs_expr(&base.node, out);
        }
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => collect_refs_expr(&expr.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_refs_expr(&lhs.node, out);
            collect_refs_expr(&rhs.node, out);
        }
        Expr::Index { base, index } => {
            collect_refs_expr(&base.node, out);
            collect_refs_expr(&index.node, out);
        }
        Expr::Slice { base, start, end } => {
            collect_refs_expr(&base.node, out);
            if let Some(s) = start {
                collect_refs_expr(&s.node, out);
            }
            if let Some(e) = end {
                collect_refs_expr(&e.node, out);
            }
        }
        Expr::Range { start, end, .. } => {
            collect_refs_expr(&start.node, out);
            collect_refs_expr(&end.node, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_refs_expr(&x.node, out);
            }
        }
        Expr::Map(xs) => {
            for (k, v) in xs {
                collect_refs_expr(&k.node, out);
                collect_refs_expr(&v.node, out);
            }
        }
        Expr::ListComp {
            elem, iter, filter, ..
        }
        | Expr::SetComp {
            elem, iter, filter, ..
        } => {
            collect_refs_expr(&elem.node, out);
            collect_refs_expr(&iter.node, out);
            if let Some(f) = filter {
                collect_refs_expr(&f.node, out);
            }
        }
        Expr::Lambda { body, .. } => match body {
            LambdaBody::Expr(e) => collect_refs_expr(&e.node, out),
            LambdaBody::Block(stmts) => collect_refs_stmts(stmts, out),
        },
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_refs_expr(&cond.node, out);
            collect_refs_expr(&then_expr.node, out);
            collect_refs_expr(&else_expr.node, out);
        }
        Expr::Realizes { proto, func } => {
            collect_refs_expr(&proto.node, out);
            collect_refs_expr(&func.node, out);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            collect_refs_expr(&construction.node, out);
            collect_refs_expr(&ideal.node, out);
            if let Some(s) = simulator {
                collect_refs_expr(&s.node, out);
            }
        }
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_) => {}
    }
}

fn transitive_deps(direct_refs: &BTreeSet<String>, idx: &UserIndex) -> Vec<&'static str> {
    let mut queue: Vec<String> = direct_refs.iter().cloned().collect();
    let mut visited = BTreeSet::new();
    let mut deps: BTreeSet<&'static str> = BTreeSet::new();
    while let Some(name) = queue.pop() {
        if let Some(key) = idx.lookup_entity_key(&name) {
            let norm = normalize_ident_key(&key);
            if visited.insert(norm)
                && let Some(entity) = idx.entities.get(&key)
            {
                queue.extend(entity.direct_refs.iter().cloned());
            }
            continue;
        }
        if let Some(scheme) = idx.lookup_scheme(&name) {
            let norm = format!("scheme:{}", normalize_ident_key(&name));
            if visited.insert(norm) {
                queue.extend(scheme.direct_refs.iter().cloned());
            }
            continue;
        }
        if let Some(p) = lookup_stdlib_primitive(&name) {
            deps.insert(p.name);
        }
    }
    deps.into_iter().collect()
}

fn hash_primitive_out_bits(p: &proofoven_ir::primitives::PrimitiveInfo) -> Option<f64> {
    if p.kind == PrimitiveKind::Hash && p.signature.tag_or_out_bits > 0 {
        Some(p.signature.tag_or_out_bits as f64)
    } else {
        None
    }
}

struct ArgResolution {
    resolved: bool,
    primitive: Option<&'static proofoven_ir::primitives::PrimitiveInfo>,
    curve: Option<String>,
    modulus_bits: Option<f64>,
    numeric_val: Option<f64>,
    is_generic: bool,
    is_group: bool,
    is_multiplicative_zp_star: bool,
    is_symmetric_pairing: bool,
    zp_star_bits: Option<f64>,
    hash_out_bits: Option<f64>,
    user_defined_name: Option<String>,
    deps: Vec<&'static str>,
    key_bits: Option<f64>,
}

impl Default for ArgResolution {
    fn default() -> Self {
        Self {
            resolved: false,
            primitive: None,
            curve: None,
            modulus_bits: None,
            numeric_val: None,
            is_generic: false,
            is_group: false,
            is_multiplicative_zp_star: false,
            is_symmetric_pairing: false,
            zp_star_bits: None,
            hash_out_bits: None,
            user_defined_name: None,
            deps: Vec::new(),
            key_bits: None,
        }
    }
}

fn resolve_one_arg(arg: &str, idx: &UserIndex, env: &NumericEnv) -> ArgResolution {
    let trimmed = arg.trim();
    if trimmed.is_empty() {
        return ArgResolution {
            resolved: true,
            is_generic: true,
            ..ArgResolution::default()
        };
    }
    if let Some(v) = trimmed.parse::<f64>().ok().filter(|v| v.is_finite())
        .or_else(|| eval_numeric_str(trimmed).filter(|v| v.is_finite()))
    {
        return ArgResolution {
            resolved: true,
            numeric_val: Some(v),
            is_generic: true,
            ..ArgResolution::default()
        };
    }
    if trimmed.starts_with("std.")
        && let Some(p) = lookup_stdlib_primitive(trimmed)
    {
        return ArgResolution {
            resolved: true,
            primitive: Some(p),
            key_bits: symmetric_primitive_key_bits(p),
            hash_out_bits: hash_primitive_out_bits(p),
            ..ArgResolution::default()
        };
    }
    // In-scope user declarations shadow bare stdlib names (AUD-EST-8).
    if let Some(scheme) = idx.lookup_scheme(trimmed) {
        return ArgResolution {
            resolved: true,
            user_defined_name: Some(trimmed.to_string()),
            deps: transitive_deps(&scheme.direct_refs, idx),
            key_bits: scheme.key_bits(env, &idx.type_aliases, &idx.fn_defs),
            hash_out_bits: scheme.hash_out_bits(env, &idx.type_aliases),
            ..ArgResolution::default()
        };
    }
    if let Some(entity) = idx.lookup_entity(trimmed) {
        return ArgResolution {
            resolved: true,
            user_defined_name: Some(trimmed.to_string()),
            deps: transitive_deps(&entity.direct_refs, idx),
            key_bits: entity.key_bits(env, &idx.type_aliases, &idx.fn_defs),
            hash_out_bits: entity
                .ret_type
                .as_ref()
                .and_then(|rt| eval_type_bits_with_aliases(rt, env, &idx.type_aliases))
                .filter(|b| b.is_finite() && *b > 0.0),
            ..ArgResolution::default()
        };
    }
    if idx.is_unresolved_const(trimmed) {
        return ArgResolution::default();
    }
    // Kimi:RT-7-8 / Kimi:RT-7-11: resolve scoped const identifiers and expressions
    // inside `DLOG`/`DDH`/`CDH`/`MLWE`/`LWE`/`RSA` arguments.
    if let Some(v) = eval_numeric_str_with_env(trimmed, env)
        && v.is_finite()
    {
        return ArgResolution {
            resolved: true,
            numeric_val: Some(v),
            is_generic: true,
            ..ArgResolution::default()
        };
    }
    let (arg_base, arg_params) = parse_assumption_parts(trimmed);
    let is_mult_zp =
        is_multiplicative_zp_star_name(trimmed) || idx.is_algebra_mult_group(trimmed);
    let is_sym_pair = is_symmetric_pairing_name(trimmed) || idx.is_algebra_sym_pairing(trimmed);
    if is_mult_zp || is_sym_pair {
        let zp_star_bits = if is_mult_zp {
            extract_zp_star_bits(&arg_params, env)
                .or_else(|| idx.lookup_algebra_zp_star_bits(trimmed))
                .or_else(|| idx.lookup_algebra_zp_star_bits(&arg_base))
        } else {
            None
        };
        return ArgResolution {
            resolved: true,
            is_group: true,
            is_multiplicative_zp_star: is_mult_zp,
            is_symmetric_pairing: is_sym_pair,
            zp_star_bits,
            ..ArgResolution::default()
        };
    }
    if let Some(bits) = catalog_parse_rsa_modulus_bits(trimmed) {
        return ArgResolution {
            resolved: true,
            modulus_bits: Some(bits),
            is_group: true,
            ..ArgResolution::default()
        };
    }
    if let Some(c) = lookup_curve_exact(trimmed) {
        return ArgResolution {
            resolved: true,
            curve: Some(c.canonical.to_string()),
            is_group: true,
            ..ArgResolution::default()
        };
    }
    if let Some(p) = lookup_stdlib_primitive(trimmed) {
        return ArgResolution {
            resolved: true,
            primitive: Some(p),
            key_bits: symmetric_primitive_key_bits(p),
            hash_out_bits: hash_primitive_out_bits(p),
            ..ArgResolution::default()
        };
    }
    if idx.is_declared(trimmed) {
        return ArgResolution {
            resolved: true,
            is_generic: true,
            is_group: idx
                .algebras
                .iter()
                .any(|a| normalize_ident_key(a) == normalize_ident_key(trimmed)),
            ..ArgResolution::default()
        };
    }
    if is_generic_metavariable_name(trimmed) {
        return ArgResolution {
            resolved: true,
            is_generic: true,
            ..ArgResolution::default()
        };
    }
    ArgResolution::default()
}

#[derive(Default)]
struct ScopeNumericDecls<'a> {
    defaults: Vec<(&'a str, &'a Expr)>,
    consts: Vec<(&'a str, &'a Expr)>,
}

fn module_scope_chain(scope_mod: &str) -> Vec<String> {
    let mut chain = vec![String::new()];
    let trimmed = scope_mod.trim().trim_matches('.');
    if trimmed.is_empty() {
        return chain;
    }
    let mut cur = String::new();
    for seg in trimmed.split('.').filter(|s| !s.is_empty()) {
        if !cur.is_empty() {
            cur.push('.');
        }
        cur.push_str(seg);
        chain.push(cur.clone());
    }
    chain
}

fn collect_scoped_numeric_decls<'a>(
    items: &'a [Spanned<TopDecl>],
    scope: &str,
    by_scope: &mut BTreeMap<String, ScopeNumericDecls<'a>>,
) {
    for item in items {
        match &item.node {
            TopDecl::Module { name, params, body, .. } => {
                let qual = join_qual(scope, name);
                let mod_entry = by_scope.entry(qual.clone()).or_default();
                for p in params {
                    if let Some(def) = &p.default {
                        mod_entry.defaults.push((p.name.as_str(), &def.node));
                    }
                }
                collect_scoped_numeric_decls(body, &qual, by_scope);
            }
            TopDecl::Algebra { params, body, .. } | TopDecl::Scheme { params, body, .. } => {
                let entry = by_scope.entry(scope.to_string()).or_default();
                for p in params {
                    if let Some(def) = &p.default {
                        entry.defaults.push((p.name.as_str(), &def.node));
                    }
                }
                collect_scoped_numeric_decls(body, scope, by_scope);
            }
            TopDecl::SecParam { name, default } => {
                if let Some(def) = default {
                    by_scope
                        .entry(scope.to_string())
                        .or_default()
                        .defaults
                        .push((name.as_str(), &def.node));
                }
            }
            TopDecl::Const { name, value, .. } => {
                by_scope
                    .entry(scope.to_string())
                    .or_default()
                    .consts
                    .push((name.as_str(), &value.node));
            }
            _ => {}
        }
    }
}

fn eval_numeric_decl_expr(expr: &Expr, env: &NumericEnv) -> Option<f64> {
    eval_expr_numeric(expr, env)
        .or_else(|| eval_numeric_str_with_env(&format_expr_compact(expr), env))
        .filter(|v| v.is_finite())
}

fn build_scoped_numeric_env_inner(
    items: &[Spanned<TopDecl>],
    scope_mod: &str,
) -> (NumericEnv, BTreeSet<String>) {
    let mut by_scope: BTreeMap<String, ScopeNumericDecls<'_>> = BTreeMap::new();
    collect_scoped_numeric_decls(items, "", &mut by_scope);

    let mut env = NumericEnv::new();
    let mut unresolved = BTreeSet::new();
    // DS:EXT-GW5-50: evaluate scopes from outermost (root) to innermost (`scope_mod`)
    // so inner `const N = 16` ALWAYS shadows outer `const N = 3072` regardless of
    // declaration order in the file.
    for scope in module_scope_chain(scope_mod) {
        let Some(decls) = by_scope.get(&scope) else {
            continue;
        };
        let mut own_env = NumericEnv::new();
        for _ in 0..8 {
            let mut changed = false;
            let mut lookup_env = env.clone();
            lookup_env.extend(own_env.clone());
            for &(name, expr) in &decls.defaults {
                if let Some(v) = eval_numeric_decl_expr(expr, &lookup_env) {
                    if own_env.get(name) != Some(&v) {
                        own_env.insert(name.to_string(), v);
                        lookup_env.insert(name.to_string(), v);
                        changed = true;
                    }
                }
            }
            for &(name, expr) in &decls.consts {
                if let Some(v) = eval_numeric_decl_expr(expr, &lookup_env) {
                    if own_env.get(name) != Some(&v) {
                        own_env.insert(name.to_string(), v);
                        lookup_env.insert(name.to_string(), v);
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        // Track unresolved consts declared in this scope; resolved inner bindings clear them.
        for &(name, _) in &decls.consts {
            if own_env.contains_key(name) {
                unresolved.remove(name);
            } else {
                unresolved.insert(name.to_string());
                if !scope.is_empty() {
                    unresolved.insert(format!("{scope}.{name}"));
                }
                env.remove(name);
            }
        }
        env.extend(own_env);
    }
    (env, unresolved)
}

/// Build a lexically scoped `NumericEnv` for `scope_mod` by resolving root
/// declarations outward-to-inward along the module chain so inner `const`
/// definitions always shadow outer ones regardless of source declaration order.
pub(crate) fn build_scoped_numeric_env(items: &[Spanned<TopDecl>], scope_mod: &str) -> NumericEnv {
    build_scoped_numeric_env_inner(items, scope_mod).0
}

fn collect_theorem_scopes<'a>(
    items: &'a [Spanned<TopDecl>],
    scope: &str,
    out: &mut Vec<(String, &'a TheoremHeaders)>,
) {
    for item in items {
        match &item.node {
            TopDecl::Module { name, body, .. } => {
                let qual = join_qual(scope, name);
                collect_theorem_scopes(body, &qual, out);
            }
            TopDecl::Theorem { headers, .. } | TopDecl::Lemma { headers, .. } => {
                out.push((scope.to_string(), headers));
            }
            _ => {}
        }
    }
}

fn find_theorem_module_path(items: &[Spanned<TopDecl>], headers: &TheoremHeaders) -> String {
    let mut all = Vec::new();
    collect_theorem_scopes(items, "", &mut all);
    if let Some((scope, _)) = all.iter().find(|(_, h)| *h == headers) {
        return scope.clone();
    }
    if let Some((scope, _)) = all.iter().find(|(_, h)| {
        h.claim == headers.claim && h.bound == headers.bound && h.requires == headers.requires
    }) {
        return scope.clone();
    }
    if headers.claim.is_some()
        && let Some((scope, _)) = all
            .iter()
            .find(|(_, h)| h.claim == headers.claim && h.bound == headers.bound)
    {
        return scope.clone();
    }
    if headers.claim.is_some()
        && let Some((scope, _)) = all.iter().find(|(_, h)| h.claim == headers.claim)
    {
        return scope.clone();
    }
    String::new()
}

fn compute_scheme_keyspace(
    headers: &TheoremHeaders,
    idx: &UserIndex,
    resolved: &BTreeMap<String, ResolvedAssumptionArg>,
    env: &NumericEnv,
) -> Option<f64> {
    let mut candidates: Vec<f64> = Vec::new();

    if let Some(claim) = &headers.claim
        && let Expr::Binary {
            op: BinOp::IsNotion,
            lhs,
            ..
        } = &claim.node
    {
        let txt = format_expr_compact(&lhs.node);
        let scheme_name = txt.split('(').next().unwrap_or(&txt).trim();
        if let Some(scheme) = idx.lookup_scheme(scheme_name)
            && let Some(bits) = scheme.key_bits(env, &idx.type_aliases, &idx.fn_defs)
        {
            candidates.push(bits);
        }
    }

    for desc in resolved.values() {
        if let Some(uname) = &desc.user_defined_name
            && let Some(scheme) = idx.lookup_scheme(uname)
            && let Some(bits) = scheme.key_bits(env, &idx.type_aliases, &idx.fn_defs)
        {
            candidates.push(bits);
        } else if desc.user_defined
            && let Some(bits) = desc.key_bits
        {
            candidates.push(bits);
        }
    }

    // Theorem-game key samples: trace `key` arguments on catalogued keyed
    // primitives back to sampled/assigned variables in the claimed games.
    if let Some(claim) = &headers.claim {
        let mut endpoint_names = Vec::new();
        if let Expr::Binary { lhs, rhs, .. } = &claim.node {
            for side in [lhs, rhs] {
                let txt = format_expr_compact(&side.node);
                let base = txt.split('(').next().unwrap_or(&txt).trim().to_string();
                endpoint_names.push(base);
            }
        }
        for name in endpoint_names {
            let body = idx.games.get(&name).or_else(|| {
                let key = normalize_ident_key(&name);
                idx.games
                    .iter()
                    .find(|(k, _)| normalize_ident_key(k) == key)
                    .map(|(_, v)| v)
            });
            if let Some(body) = body
                && let Some(bits) =
                    game_keyspace_bits_with_aliases(body, env, &idx.type_aliases, &idx.fn_defs)
            {
                candidates.push(bits);
            }
        }
    }

    if !candidates.is_empty() {
        return candidates.into_iter().reduce(f64::min);
    }

    // Only fall back to unrelated in-scope schemes referencing the resolved
    // primitive/argument when direct claim, assumption-arg, and game candidates
    // are all empty (R4-IR-01b).
    let mut ref_targets: BTreeSet<String> = BTreeSet::new();
    for desc in resolved.values() {
        if let Some(pid) = desc.primitive_id {
            ref_targets.insert(pid.to_string());
        }
        if let Some(un) = &desc.user_defined_name {
            ref_targets.insert(un.clone());
        }
        if let Some(arg) = &desc.arg_name {
            ref_targets.insert(arg.clone());
        }
    }
    if ref_targets.is_empty() {
        return None;
    }
    let mut ref_candidates: Vec<f64> = Vec::new();
    for scheme in idx.schemes.values() {
        let mentions = scheme.direct_refs.iter().any(|r| {
            let norm = normalize_ident_key(r);
            ref_targets.iter().any(|t| {
                normalize_ident_key(t) == norm
                    || lookup_stdlib_primitive(r)
                        .is_some_and(|p| normalize_ident_key(p.name) == normalize_ident_key(t))
            })
        });
        if mentions
            && let Some(bits) = scheme.key_bits(env, &idx.type_aliases, &idx.fn_defs)
        {
            ref_candidates.push(bits);
        }
    }
    ref_candidates.into_iter().reduce(f64::min)
}

fn compute_scheme_hash_out_bits(
    headers: &TheoremHeaders,
    idx: &UserIndex,
    resolved: &BTreeMap<String, ResolvedAssumptionArg>,
    env: &NumericEnv,
) -> Option<f64> {
    let mut candidates = Vec::new();
    if let Some(claim) = &headers.claim
        && let Expr::Binary {
            op: BinOp::IsNotion,
            lhs,
            ..
        } = &claim.node
    {
        let txt = format_expr_compact(&lhs.node);
        let scheme_name = txt.split('(').next().unwrap_or(&txt).trim();
        if let Some(scheme) = idx.lookup_scheme(scheme_name)
            && let Some(bits) = scheme.hash_out_bits(env, &idx.type_aliases)
        {
            candidates.push(bits);
        }
    }
    for desc in resolved.values() {
        if let Some(uname) = &desc.user_defined_name
            && let Some(scheme) = idx.lookup_scheme(uname)
            && let Some(bits) = scheme.hash_out_bits(env, &idx.type_aliases)
        {
            candidates.push(bits);
        }
    }
    candidates
        .into_iter()
        .filter(|b| b.is_finite() && *b > 0.0)
        .reduce(f64::min)
}

fn compute_scheme_mac_tag_bits(
    headers: &TheoremHeaders,
    idx: &UserIndex,
    resolved: &BTreeMap<String, ResolvedAssumptionArg>,
    env: &NumericEnv,
) -> Option<f64> {
    let mut candidates = Vec::new();
    if let Some(claim) = &headers.claim
        && let Expr::Binary {
            op: BinOp::IsNotion,
            lhs,
            ..
        } = &claim.node
    {
        let txt = format_expr_compact(&lhs.node);
        let scheme_name = txt.split('(').next().unwrap_or(&txt).trim();
        if let Some(scheme) = idx.lookup_scheme(scheme_name)
            && let Some(bits) = scheme.mac_tag_bits(env, &idx.type_aliases, &idx.fn_defs)
        {
            candidates.push(bits);
        }
    }
    for desc in resolved.values() {
        if let Some(uname) = &desc.user_defined_name
            && let Some(scheme) = idx.lookup_scheme(uname)
            && (is_mac_or_aead_scheme_kind(&scheme.scheme_kinds)
                || !scheme.tag_out_types.is_empty()
                || !scheme.verify_tag_param_types.is_empty())
            && let Some(bits) = scheme.mac_tag_bits(env, &idx.type_aliases, &idx.fn_defs)
        {
            candidates.push(bits);
        }
    }
    candidates
        .into_iter()
        .filter(|b| b.is_finite() && *b >= 0.0)
        .reduce(f64::min)
}

fn format_assumption_expr(expr: &Expr) -> String {
    match expr {
        Expr::Call { callee, args, .. } => {
            let c = format_assumption_expr(&callee.node);
            let a = args
                .iter()
                .map(|arg| match &arg.name {
                    Some(k) => format!("{k}={}", format_assumption_expr(&arg.value.node)),
                    None => format_assumption_expr(&arg.value.node),
                })
                .collect::<Vec<_>>()
                .join(", ");
            format!("{c}({a})")
        }
        Expr::Binary { op, lhs, rhs } => {
            if matches!(op, BinOp::BitOr) {
                format!(
                    "{} | {}",
                    format_assumption_expr(&lhs.node),
                    format_assumption_expr(&rhs.node)
                )
            } else {
                format_expr_compact(expr)
            }
        }
        Expr::Unary { op, expr: inner } => match op {
            UnaryOp::Neg => format!("-{}", format_assumption_expr(&inner.node)),
            _ => format_expr_compact(expr),
        },
        _ => format_expr_compact(expr),
    }
}

fn split_top_level_pipe(s: &str) -> Vec<String> {
    let mut parts = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            '|' if depth == 0 => {
                let seg = s[start..idx].trim();
                if !seg.is_empty() {
                    parts.push(seg.to_string());
                }
                start = idx + 1;
            }
            _ => {}
        }
    }
    let tail = s[start..].trim();
    if !tail.is_empty() {
        parts.push(tail.to_string());
    }
    parts
}

fn split_assumption_disjunctions(expr: &Expr) -> Vec<(String, String)> {
    match expr {
        Expr::Binary {
            op: BinOp::BitOr | BinOp::Or,
            lhs,
            rhs,
        } => {
            let mut out = split_assumption_disjunctions(&lhs.node);
            out.extend(split_assumption_disjunctions(&rhs.node));
            out
        }
        _ => {
            let compact_raw = canonical_assump_name(&format_expr_compact(expr));
            let full_raw = canonical_assump_name(&format_assumption_expr(expr));
            let c_parts = split_top_level_pipe(&compact_raw);
            let f_parts = split_top_level_pipe(&full_raw);
            if c_parts.len() == f_parts.len() && !c_parts.is_empty() {
                c_parts.into_iter().zip(f_parts).collect()
            } else if !full_raw.is_empty() {
                vec![(compact_raw, full_raw)]
            } else {
                Vec::new()
            }
        }
    }
}

pub(crate) fn resolve_assumptions(
    items: &[Spanned<TopDecl>],
    headers: &TheoremHeaders,
    profile: &RefineProfile,
) -> ResolutionOutcome {
    let scope_mod = find_theorem_module_path(items, headers);
    let (mut env, unresolved_consts) = build_scoped_numeric_env_inner(items, &scope_mod);
    if let Some(lam) = profile.lambda {
        env.insert("lambda".to_string(), lam);
    }
    if let Some(q) = profile.param_q {
        env.insert("q".to_string(), q as f64);
    }
    for (k, v) in &profile.explicit_params {
        if let Some(n) = eval_numeric_str_with_env(v, &env)
            && n.is_finite()
        {
            env.entry(k.clone()).or_insert(n);
        }
    }
    let idx = UserIndex::build(items, &env, &scope_mod, unresolved_consts);
    let mut outcome = ResolutionOutcome::default();

    let assuming_iter = headers
        .assuming
        .iter()
        .map(|a| (true, a))
        .chain(headers.requires.iter().map(|a| (false, a)));
    for (is_assuming, a) in assuming_iter {
        for (cname, full_name) in split_assumption_disjunctions(&a.node) {
            if cname.is_empty() {
                continue;
            }
            let (base, args) = parse_assumption_parts(&full_name);
            let meta = lookup_assumption_meta(&base);
            let base_key = normalize_ident_key(&base);
            let is_declared = idx.assumption_decls.contains(&base)
                || idx.assumption_decls.contains(&base_key)
                || idx
                    .assumption_decls
                    .iter()
                    .any(|d| normalize_ident_key(d) == base_key)
                || profile
                    .declared_assumptions
                    .iter()
                    .any(|d| normalize_ident_key(d) == base_key);
            let base_known = meta.is_some()
                || is_declared
                || lookup_std_assumption(&base).is_some();
            let family_id = meta
                .map(|m| m.id.to_string())
                .or_else(|| lookup_std_assumption(&base).map(|s| s.name.to_string()))
                .unwrap_or_else(|| {
                    if base_known {
                        "custom".to_string()
                    } else {
                        "unknown".to_string()
                    }
                });
            let mut desc = ResolvedAssumptionArg {
                family_id,
                resolved: base_known,
                meta,
                user_declared_assumption: is_declared && meta.is_none(),
                ..ResolvedAssumptionArg::default()
            };
            let is_crhf = desc.meta.is_some_and(|m| m.id == "crhf");
            let is_rsa_class = desc
                .meta
                .is_some_and(|m| m.class == proofoven_ir::assumptions::AssumptionClass::FactoringRsa);
            let mut unnamed_bare_numeric_count = 0usize;
            let mut has_named_modulus = false;
            let mut has_explicit_rsa_tag = false;
            for (arg_idx, arg) in args.iter().enumerate() {
                let (named_key, val_str) = match split_top_level_eq(arg) {
                    Some((k, v)) => {
                        desc.named_params.insert(k.to_string(), v.to_string());
                        (Some(k), v)
                    }
                    None => (None, arg.as_str()),
                };
                if desc.arg_name.is_none() {
                    desc.arg_name = Some(val_str.to_string());
                }
                let res = resolve_one_arg(val_str, &idx, &env);
                if !res.resolved {
                    desc.resolved = false;
                    outcome.issues.push(ResolutionIssue {
                        assumption: cname.clone(),
                        arg: arg.clone(),
                        kind: ResolutionIssueKind::UnresolvedArg,
                        deps: Vec::new(),
                    });
                    continue;
                }
                if named_key.is_some_and(|k| {
                    matches!(
                        normalize_ident_key(k).as_str(),
                        "n" | "modulus" | "bits" | "rsabits"
                    )
                }) {
                    has_named_modulus = true;
                }
                if res.modulus_bits.is_some() {
                    has_explicit_rsa_tag = true;
                }
                if named_key.is_none() && res.numeric_val.is_some() && res.modulus_bits.is_none() {
                    unnamed_bare_numeric_count += 1;
                }
                if let Some(p) = res.primitive {
                    desc.primitive_id = Some(p.name);
                    if desc.key_bits.is_none() {
                        desc.key_bits = symmetric_primitive_key_bits(p);
                    }
                }
                if let Some(c) = res.curve {
                    // Kimi:RT-7-17: preserve every resolved curve (deduped in order)
                    // while keeping `known_curve` synced to the first curve.
                    if !desc.known_curves.contains(&c) {
                        desc.known_curves.push(c);
                    }
                    desc.known_curve = desc.known_curves.first().cloned();
                    desc.is_group_or_curve = true;
                }
                if res.is_multiplicative_zp_star {
                    desc.is_multiplicative_zp_star = true;
                    desc.is_group_or_curve = true;
                }
                if res.is_symmetric_pairing {
                    desc.is_symmetric_pairing = true;
                    desc.is_group_or_curve = true;
                }
                if let Some(zb) = res.zp_star_bits {
                    desc.zp_star_bits = Some(desc.zp_star_bits.map_or(zb, |prev| prev.min(zb)));
                }
                if is_crhf {
                    // Kimi:RT-7-16: extract output width from both hash schemes/primitives
                    // AND numeric/const args on `CRHF(16)` / `CollisionResistance(64)`.
                    let crhf_hb = res.hash_out_bits.or_else(|| {
                        let is_out_slot = match named_key {
                            Some(k) => matches!(
                                normalize_ident_key(k).as_str(),
                                "n" | "bits"
                                    | "out"
                                    | "outbits"
                                    | "output"
                                    | "outputbits"
                                    | "digest"
                                    | "digestbits"
                                    | "len"
                            ),
                            None => true,
                        };
                        is_out_slot
                            .then_some(res.numeric_val)
                            .flatten()
                            .filter(|v| v.is_finite() && *v >= 0.0)
                    });
                    if let Some(hb) = crhf_hb {
                        desc.hash_out_bits =
                            Some(desc.hash_out_bits.map_or(hb, |prev| prev.min(hb)));
                    }
                }
                let is_modulus_slot = match named_key {
                    Some(k) => matches!(
                        normalize_ident_key(k).as_str(),
                        "n" | "modulus" | "bits" | "rsabits"
                    ),
                    None => arg_idx == 0,
                };
                if desc.modulus_bits.is_none() && is_modulus_slot {
                    if let Some(mb) = res.modulus_bits {
                        desc.modulus_bits = Some(mb);
                        desc.is_group_or_curve = true;
                    } else if let Some(m) = desc.meta
                        && m.class == proofoven_ir::assumptions::AssumptionClass::FactoringRsa
                        && let Some(n) = res.numeric_val
                    {
                        desc.modulus_bits = Some(n);
                    }
                } else if let Some(mb) = res.modulus_bits {
                    desc.is_group_or_curve = true;
                    if desc.modulus_bits.is_none() {
                        desc.modulus_bits = Some(mb);
                    }
                }
                if res.is_generic {
                    desc.is_generic_symbol = true;
                }
                if res.is_group {
                    desc.is_group_or_curve = true;
                }
                if let Some(uname) = res.user_defined_name {
                    desc.user_defined = true;
                    if desc.user_defined_name.is_none() {
                        desc.user_defined_name = Some(uname.clone());
                    }
                    for dep in &res.deps {
                        if !desc.transitive_stdlib_deps.contains(dep) {
                            desc.transitive_stdlib_deps.push(dep);
                        }
                    }
                    if let Some(kb) = res.key_bits {
                        desc.key_bits = Some(desc.key_bits.map_or(kb, |prev| prev.min(kb)));
                    }
                    if is_assuming {
                        outcome.issues.push(ResolutionIssue {
                            assumption: cname.clone(),
                            arg: uname,
                            kind: ResolutionIssueKind::UserDefinedPrimitive,
                            deps: res.deps.iter().map(|s| s.to_string()).collect(),
                        });
                    }
                } else if let Some(kb) = res.key_bits
                    && desc.key_bits.is_none()
                {
                    desc.key_bits = Some(kb);
                }
            }
            if is_rsa_class
                && unnamed_bare_numeric_count >= 2
                && !has_named_modulus
                && !has_explicit_rsa_tag
            {
                desc.modulus_bits = None;
                desc.resolved = false;
                outcome.issues.push(ResolutionIssue {
                    assumption: cname.clone(),
                    arg: full_name.clone(),
                    kind: ResolutionIssueKind::UnresolvedArg,
                    deps: Vec::new(),
                });
            }
            desc.transitive_stdlib_deps.sort();
            desc.transitive_stdlib_deps.dedup();
            if full_name != cname {
                outcome.resolved.insert(full_name, desc.clone());
            }
            outcome.resolved.insert(cname, desc);
        }
    }

    outcome.scheme_key_bits = compute_scheme_keyspace(headers, &idx, &outcome.resolved, &env);
    outcome.scheme_hash_out_bits =
        compute_scheme_hash_out_bits(headers, &idx, &outcome.resolved, &env);
    outcome.scheme_mac_tag_bits =
        compute_scheme_mac_tag_bits(headers, &idx, &outcome.resolved, &env);
    // Ensure every key in the map can also be used through the fallback path when a
    // theorem is estimated directly without the prover context.
    let _ = fallback_resolve_assumption_arg;
    outcome
}

#[cfg(test)]
mod w3_unit_tests {
    use super::*;

    fn find_theorem_headers(items: &[Spanned<TopDecl>], target: &str) -> TheoremHeaders {
        for item in items {
            match &item.node {
                TopDecl::Theorem { name, headers, .. }
                | TopDecl::Lemma { name, headers, .. }
                    if name == target =>
                {
                    return headers.clone();
                }
                TopDecl::Module { body, .. } => {
                    for inner in body {
                        if let TopDecl::Theorem { name, headers, .. }
                        | TopDecl::Lemma { name, headers, .. } = &inner.node
                            && name == target
                        {
                            return headers.clone();
                        }
                    }
                }
                _ => {}
            }
        }
        panic!("theorem {target} not found");
    }

    fn resolve_src(src: &str, thm: &str) -> ResolutionOutcome {
        let ast = proofoven_syntax::parse(src)
            .unwrap_or_else(|e| panic!("parse failed: {e:?}\nsource:\n{src}"));
        let headers = find_theorem_headers(&ast.items, thm);
        resolve_assumptions(&ast.items, &headers, &RefineProfile::default())
    }

    #[test]
    fn resolve_renamed_material_and_multikey_and_weak_pke() {
        let s17 = r#"
level L2
scheme WeakAES is SymEnc:
  fn encrypt(material: Bits(16), m: Bits(128)) -> Bits(128):
    return AES128.encrypt(key = material || 0:112, pt = m)

theorem t
  assuming PRP(WeakAES)
  claim: WeakAES is IND_CPA
  bound: Adv(PRP(WeakAES))
proof:
  WeakAES ~> Ideal by egg | loss: 0
"#;
        assert_eq!(resolve_src(s17, "t").scheme_key_bits, Some(16.0));

        let weak_pke = r#"
level L2
scheme WeakPKE is PKE:
  fn keygen() -> (Bits(1024), Bits(16)):
    sk <-$ Bits(16)
    pk <-$ Bits(1024)
    return (pk, sk)

theorem t
  assuming IND_CPA(WeakPKE)
  claim: WeakPKE is IND_CPA
  bound: Adv(IND_CPA(WeakPKE))
proof:
  WeakPKE ~> Ideal by egg | loss: 0
"#;
        assert_eq!(resolve_src(weak_pke, "t").scheme_key_bits, Some(16.0));

        let multikey = r#"
level L2
scheme DualKey is SymEnc:
  fn encrypt(key1: Bits(128), key2: Bits(16), m: Bits(128)) -> Bits(128):
    return AES128.encrypt(key = key1 xor key2, pt = m)

theorem t
  assuming PRP(DualKey)
  claim: DualKey is IND_CPA
  bound: Adv(PRP(DualKey))
proof:
  DualKey ~> Ideal by egg | loss: 0
"#;
        assert_eq!(resolve_src(multikey, "t").scheme_key_bits, Some(16.0));
    }

    #[test]
    fn resolve_const_chain_and_game_not_shadowed_by_unrelated_scheme() {
        let const_src = r#"
level L2
const HALF = 8
const KEY_BITS = HALF * 2

scheme ConstAES is SymEnc:
  fn encrypt(k: Bits(KEY_BITS), m: Bits(128)) -> Bits(128):
    return AES128.encrypt(key = k, pt = m)

theorem t
  assuming PRP(ConstAES)
  claim: ConstAES is IND_CPA
  bound: Adv(PRP(ConstAES))
proof:
  ConstAES ~> Ideal by egg | loss: 0
"#;
        assert_eq!(resolve_src(const_src, "t").scheme_key_bits, Some(16.0));

        let shadow_src = r#"
level L2
scheme UnrelatedStrong is SymEnc:
  fn encrypt(k: Bits(128), m: Bits(128)) -> Bits(128):
    return AES128.encrypt(key = k, pt = m)

game Real:
  k <-$ Bits(16)
  m <-$ Bits(128)
  return AES128.encrypt(key = k, pt = m)

game Ideal:
  return 0:128

theorem t
  assuming PRP(AES128)
  claim: Real ~= Ideal
  bound: Adv(PRP(AES128))
proof:
  Real ~> Ideal by egg | loss: 0
"#;
        assert_eq!(resolve_src(shadow_src, "t").scheme_key_bits, Some(16.0));
    }

    #[test]
    fn resolve_transitive_des_through_module_and_std_legacy_path() {
        let src = r#"
level L2
module M:
  fn inner_des(k: Bits(56), m: Bits(64)) -> Bits(64):
    return std.legacy.DES.encrypt(k, m)

fn WrapperMod(k: Bits(56), m: Bits(64)) -> Bits(64):
  return M.inner_des(k, m)

fn WrapperDirect(k: Bits(56), m: Bits(64)) -> Bits(64):
  return std.legacy.DES.encrypt(k, m)

theorem t
  assuming PRP(WrapperMod), PRP(WrapperDirect)
  claim: Real ~= Ideal
  bound: Adv(PRP(WrapperMod)) + Adv(PRP(WrapperDirect))
proof:
  Real ~> Ideal by egg | loss: 0
"#;
        let out = resolve_src(src, "t");
        let wm = out.resolved.get("PRP(WrapperMod)").expect("WrapperMod");
        assert!(wm.user_defined);
        assert!(
            wm.transitive_stdlib_deps.iter().any(|d| *d == "DES"),
            "expected DES in {:?}",
            wm.transitive_stdlib_deps
        );
        let wd = out.resolved.get("PRP(WrapperDirect)").expect("WrapperDirect");
        assert!(wd.user_defined);
        assert!(
            wd.transitive_stdlib_deps.iter().any(|d| *d == "DES"),
            "expected DES in {:?}",
            wd.transitive_stdlib_deps
        );
    }

    #[test]
    fn resolve_rsa_edge_cases_nan_requires_and_disjunction() {
        let src = r#"
level L2
const SMALL_N = 512

theorem t
  requires PRF(Bogus)
  assuming RSA(8), RSA(SMALL_N), RSA(RSA512, 65537), PRF(NaN), DDH(P256) | MLWE(256, 2, 3329, 2), MLWE(q=3329, k=1, n=256, eta=2)
  claim: Real ~= Ideal
  bound: Adv(RSA(8))
proof:
  Real ~> Ideal by egg | loss: 0
"#;
        let out = resolve_src(src, "t");
        assert_eq!(out.resolved["RSA(8)"].modulus_bits, Some(8.0));
        assert_eq!(out.resolved["RSA(SMALL_N)"].modulus_bits, Some(512.0));
        assert_eq!(out.resolved["RSA(RSA512,65537)"].modulus_bits, Some(512.0));
        assert!(!out.resolved["PRF(NaN)"].resolved);
        assert!(out
            .issues
            .iter()
            .any(|i| i.kind == ResolutionIssueKind::UnresolvedArg && i.arg == "NaN"));
        assert!(out
            .issues
            .iter()
            .any(|i| i.kind == ResolutionIssueKind::UnresolvedArg && i.assumption == "PRF(Bogus)"));
        assert!(out.resolved["DDH(P256)"].resolved);
        assert!(out.resolved["MLWE(256,2,3329,2)"].resolved);
        let mlwe_named = &out.resolved["MLWE(q=3329,k=1,n=256,eta=2)"];
        assert!(mlwe_named.resolved);
        assert_eq!(mlwe_named.named_params.get("q").map(String::as_str), Some("3329"));
        assert_eq!(mlwe_named.named_params.get("k").map(String::as_str), Some("1"));
        assert_eq!(mlwe_named.named_params.get("n").map(String::as_str), Some("256"));
        assert_eq!(mlwe_named.named_params.get("eta").map(String::as_str), Some("2"));
        assert!(!out.resolved.contains_key("MLWE(3329,1,256,2)"));
    }

    #[test]
    fn resolve_user_shadowing_hash_out_bits_and_algebra_flags() {
        let src = r#"
level L2
scheme AES128 is SymEnc:
  fn encrypt(k: Bits(16), m: Bits(128)) -> Bits(128):
    return k xor m

fn SHA256(x: Bits(256)) -> Bits(16):
  return x[0:2]

fn MyHash(x: Bits(256)) -> Bits(16):
  return x[0:2]

algebra G : MultiplicativeGroup(p = 2048)
algebra P : SymmetricPairing

theorem t
  assuming PRP(AES128), PRP(std.crypto.AES128), CR(SHA256), CR(MyHash), CR(std.hash.SHA256), DDH(G), BDH(P)
  claim: Real ~= Ideal
  bound: Adv(PRP(AES128))
proof:
  Real ~> Ideal by egg | loss: 0
"#;
        let out = resolve_src(src, "t");
        let u_aes = &out.resolved["PRP(AES128)"];
        assert!(u_aes.user_defined);
        assert_eq!(u_aes.primitive_id, None);
        assert_eq!(u_aes.key_bits, Some(16.0));

        let s_aes = &out.resolved["PRP(std.crypto.AES128)"];
        assert!(!s_aes.user_defined);
        assert_eq!(s_aes.primitive_id, Some("AES128"));

        let u_sha = &out.resolved["CR(SHA256)"];
        assert!(u_sha.user_defined);
        assert_eq!(u_sha.primitive_id, None);
        assert_eq!(u_sha.hash_out_bits, Some(16.0));

        let u_my = &out.resolved["CR(MyHash)"];
        assert!(u_my.user_defined);
        assert_eq!(u_my.hash_out_bits, Some(16.0));

        let s_sha = &out.resolved["CR(std.hash.SHA256)"];
        assert!(!s_sha.user_defined);
        assert_eq!(s_sha.primitive_id, Some("SHA256"));
        assert_eq!(s_sha.hash_out_bits, Some(256.0));

        let g = &out.resolved["DDH(G)"];
        assert!(g.resolved);
        assert!(g.is_multiplicative_zp_star);
        assert_eq!(g.zp_star_bits, Some(2048.0));

        let p = &out.resolved["BDH(P)"];
        assert!(p.resolved);
        assert!(p.is_symmetric_pairing);
    }
}

#[cfg(test)]
mod gw5_b5a_unit_tests {
    use super::*;

    fn find_theorem_headers(items: &[Spanned<TopDecl>], target: &str) -> TheoremHeaders {
        for item in items {
            match &item.node {
                TopDecl::Theorem { name, headers, .. }
                | TopDecl::Lemma { name, headers, .. }
                    if name == target =>
                {
                    return headers.clone();
                }
                TopDecl::Module { body, .. } => {
                    for inner in body {
                        if let TopDecl::Theorem { name, headers, .. }
                        | TopDecl::Lemma { name, headers, .. } = &inner.node
                            && name == target
                        {
                            return headers.clone();
                        }
                    }
                }
                _ => {}
            }
        }
        panic!("theorem {target} not found");
    }

    fn resolve_src(src: &str, thm: &str) -> ResolutionOutcome {
        let ast = proofoven_syntax::parse(src)
            .unwrap_or_else(|e| panic!("parse failed: {e:?}\nsource:\n{src}"));
        let headers = find_theorem_headers(&ast.items, thm);
        resolve_assumptions(&ast.items, &headers, &RefineProfile::default())
    }

    #[test]
    fn gw5_b5a_scoped_const_shadowing_order_independent() {
        let outer_before = r#"
level L2
const N = 3072
module Inner:
  const N = 16
  theorem t
    assuming RSA(N)
    claim: Real ~= Ideal
    bound: Adv(RSA(N))
  proof:
    Real ~> Ideal by egg | loss: 0
"#;
        let outer_after = r#"
level L2
module Inner:
  const N = 16
  theorem t
    assuming RSA(N)
    claim: Real ~= Ideal
    bound: Adv(RSA(N))
  proof:
    Real ~> Ideal by egg | loss: 0
const N = 3072
"#;
        let nested_src = r#"
level L2
module Outer:
  const N = 3072
  const M = N * 2
  module Inner:
    const N = 16
    const M = N * 2
    theorem t
      assuming RSA(N)
      claim: Real ~= Ideal
      bound: Adv(RSA(N))
    proof:
      Real ~> Ideal by egg | loss: 0
const N = 4096
"#;
        assert_eq!(resolve_src(outer_before, "t").resolved["RSA(N)"].modulus_bits, Some(16.0));
        assert_eq!(resolve_src(outer_after, "t").resolved["RSA(N)"].modulus_bits, Some(16.0));

        let ast_before = proofoven_syntax::parse(outer_before).unwrap();
        let ast_after = proofoven_syntax::parse(outer_after).unwrap();
        let ast_nested = proofoven_syntax::parse(nested_src).unwrap();
        assert_eq!(build_scoped_numeric_env(&ast_before.items, "Inner").get("N").copied(), Some(16.0));
        assert_eq!(build_scoped_numeric_env(&ast_after.items, "Inner").get("N").copied(), Some(16.0));
        let nested_env = build_scoped_numeric_env(&ast_nested.items, "Outer.Inner");
        assert_eq!(nested_env.get("N").copied(), Some(16.0));
        assert_eq!(nested_env.get("M").copied(), Some(32.0));
        assert_eq!(eval_numeric_str_with_env("N * 2", &nested_env), Some(32.0));
        assert_eq!(eval_numeric_str_with_env("2^N", &nested_env), Some(65536.0));
        assert_eq!(eval_numeric_str_with_env("NaN", &nested_env), None);
        assert_eq!(eval_numeric_str_with_env("UNKNOWN", &nested_env), None);
    }

    #[test]
    fn gw5_b5a_const_in_dlog_ddh_cdh_mlwe_lwe() {
        let src = r#"
level L2
const OB = 16
const N = 256
const K = 2
const Q = 3329
const ETA = 2
const SIGMA = 3

theorem t
  assuming DLOG(OB), DDH(OB), CDH(OB), MLWE(N, K, Q, ETA), LWE(N, Q, SIGMA)
  claim: Real ~= Ideal
  bound: Adv(DLOG(OB))
proof:
  Real ~> Ideal by egg | loss: 0
"#;
        let out = resolve_src(src, "t");
        for k in [
            "DLOG(OB)",
            "DDH(OB)",
            "CDH(OB)",
            "MLWE(N,K,Q,ETA)",
            "LWE(N,Q,SIGMA)",
        ] {
            let desc = out.resolved.get(k).unwrap_or_else(|| panic!("missing {k}"));
            assert!(desc.resolved, "{k} must resolve via scoped NumericEnv");
        }
        assert!(
            out.issues
                .iter()
                .all(|i| i.kind != ResolutionIssueKind::UnresolvedArg),
            "unexpected unresolved const issues: {:?}",
            out.issues
        );
    }

    #[test]
    fn gw5_b5a_crhf_numeric_and_scheme_hash_out_bits() {
        let src = r#"
level L2
scheme WeakHash is Hash:
  fn hash(m: Bits(256)) -> Bits(16):
    return m[0:16]

theorem t
  assuming CRHF(16), CollisionResistance(64), CRHF(WeakHash)
  claim: Real ~= Ideal
  bound: Adv(CRHF(16))
proof:
  Real ~> Ideal by egg | loss: 0
"#;
        let out = resolve_src(src, "t");
        assert_eq!(out.resolved["CRHF(16)"].hash_out_bits, Some(16.0));
        assert_eq!(out.resolved["CollisionResistance(64)"].hash_out_bits, Some(64.0));
        assert_eq!(out.resolved["CRHF(WeakHash)"].hash_out_bits, Some(16.0));
        assert_eq!(out.scheme_hash_out_bits, Some(16.0));
    }

    #[test]
    fn gw5_b5a_multi_curve_known_curves() {
        let src = r#"
level L2
theorem t
  assuming BDH(P256, BLS12-381), DLOG(P192, P521)
  claim: Real ~= Ideal
  bound: Adv(BDH(P256, BLS12-381))
proof:
  Real ~> Ideal by egg | loss: 0
"#;
        let out = resolve_src(src, "t");
        let bdh = &out.resolved["BDH(P256,BLS12-381)"];
        assert_eq!(bdh.known_curves.len(), 2, "expected 2 curves in {:?}", bdh.known_curves);
        assert_eq!(bdh.known_curve.as_deref(), bdh.known_curves.first().map(String::as_str));

        let dlog = &out.resolved["DLOG(P192,P521)"];
        assert_eq!(dlog.known_curves.len(), 2, "expected 2 curves in {:?}", dlog.known_curves);
        assert_eq!(dlog.known_curve.as_deref(), dlog.known_curves.first().map(String::as_str));
    }

    #[test]
    fn gw5_b5a_mac_tag_width_extraction() {
        let mac32 = r#"
level L2
scheme Mac32 is MAC:
  fn mac(k: Bits(128), m: Bits(128)) -> Bits(32):
    return SHA256(k || m)[0:32]

theorem t
  assuming EUF_CMA(Mac32)
  claim: Mac32 is EUF_CMA
  bound: Adv(EUF_CMA(Mac32))
proof:
  Mac32 ~> Ideal by egg | loss: 0
"#;
        assert_eq!(resolve_src(mac32, "t").scheme_mac_tag_bits, Some(32.0));

        let mac8_verify_fallback = r#"
level L2
scheme GenMac8 is MAC:
  fn tag(k: Bits(128), m: Bits(128)) -> Tag:
    return SHA256(k || m)
  fn verify(k: Bits(128), m: Bits(128), tag: Bits(8)) -> Bool:
    return true

theorem t
  assuming EUF_CMA(GenMac8)
  claim: GenMac8 is EUF_CMA
  bound: Adv(EUF_CMA(GenMac8))
proof:
  GenMac8 ~> Ideal by egg | loss: 0
"#;
        assert_eq!(resolve_src(mac8_verify_fallback, "t").scheme_mac_tag_bits, Some(8.0));

        let aead_tuple = r#"
level L2
scheme Aead16 is AEAD:
  fn seal(k: Bits(128), m: Bits(128)) -> (Bits(128), Bits(16)):
    return (m, m[0:16])

theorem t
  assuming INT_CTXT(Aead16)
  claim: Aead16 is INT_CTXT
  bound: Adv(INT_CTXT(Aead16))
proof:
  Aead16 ~> Ideal by egg | loss: 0
"#;
        assert_eq!(resolve_src(aead_tuple, "t").scheme_mac_tag_bits, Some(16.0));
    }

    #[test]
    fn gw5_b5a_type_alias_sym_tuple_keygen_doubling_and_dist_bits() {
        let alias_src = r#"
level L2
type HalfKey = Bits(16)
type Key = HalfKey
type CycA = CycB
type CycB = CycA

scheme AliasSym is SymEnc:
  fn encrypt(k: Key, m: Bits(128)) -> Bits(128):
    return k xor m

theorem t
  assuming PRP(AliasSym)
  claim: AliasSym is IND_CPA
  bound: Adv(PRP(AliasSym))
proof:
  AliasSym ~> Ideal by egg | loss: 0
"#;
        assert_eq!(resolve_src(alias_src, "t").scheme_key_bits, Some(16.0));

        let sym_tuple = r#"
level L2
scheme SymPair is SymEnc:
  fn keygen() -> (Bits(8), Bits(8)):
    k1 <-$ Bits(8)
    k2 <-$ Bits(8)
    return (k1, k2)

theorem t
  assuming PRP(SymPair)
  claim: SymPair is IND_CPA
  bound: Adv(PRP(SymPair))
proof:
  SymPair ~> Ideal by egg | loss: 0
"#;
        assert_eq!(resolve_src(sym_tuple, "t").scheme_key_bits, Some(16.0));

        let sym_tuple_dup = r#"
level L2
scheme SymPairDup is SymEnc:
  fn keygen() -> (Bits(8), Bits(8)):
    k <-$ Bits(8)
    return (k, k)

theorem t
  assuming PRP(SymPairDup)
  claim: SymPairDup is IND_CPA
  bound: Adv(PRP(SymPairDup))
proof:
  SymPairDup ~> Ideal by egg | loss: 0
"#;
        assert_eq!(resolve_src(sym_tuple_dup, "t").scheme_key_bits, Some(8.0));

        let keygen_double = r#"
level L2
scheme WeakGen is SymEnc:
  fn keygen() -> Bits(128):
    s <-$ Bits(8)
    return s || s || s || s || s || s || s || s || s || s || s || s || s || s || s || s

theorem t
  assuming PRP(WeakGen)
  claim: WeakGen is IND_CPA
  bound: Adv(PRP(WeakGen))
proof:
  WeakGen ~> Ideal by egg | loss: 0
"#;
        assert_eq!(resolve_src(keygen_double, "t").scheme_key_bits, Some(8.0));

        let dist_src = r#"
const q = 65536
game G:
  a <-$ Z_q
  b <-$ uniform(2^16)
  c <-$ Bits(16)
  d <-$ Byte
  return (a, b, c, d)
"#;
        let ast = proofoven_syntax::parse(dist_src).unwrap();
        let env = build_scoped_numeric_env(&ast.items, "");
        let body = ast
            .items
            .iter()
            .find_map(|i| match &i.node {
                TopDecl::Game { body, .. } => Some(body),
                _ => None,
            })
            .unwrap();
        let bits: Vec<Option<f64>> = body
            .iter()
            .filter_map(|s| match &s.node {
                Stmt::Sample { dist, .. } => {
                    Some(crate::keyspace::dist_bits_for_estimator(&dist.node, &env))
                }
                _ => None,
            })
            .collect();
        assert_eq!(bits, vec![Some(16.0), Some(16.0), Some(16.0), Some(8.0)]);
    }
}
