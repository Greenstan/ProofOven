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
    eval_expr_numeric, eval_secret_key_type_bits, eval_type_bits, game_keyspace_bits_with_fns,
    is_key_param_name, scheme_method_keyspace_bits_with_fns, type_arg_numeric, FnDefs, NumericEnv,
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
    fn key_bits(&self, env: &NumericEnv, fn_defs: &FnDefs) -> Option<f64> {
        let mut candidates = Vec::new();
        for t in &self.key_param_types {
            if let Some(bits) = eval_type_bits(t, env) {
                candidates.push(bits);
            }
        }
        if let Some((params, body)) = &self.fn_def {
            if let Some(bits) = scheme_method_keyspace_bits_with_fns(params, body, env, fn_defs) {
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
    methods: Vec<(Vec<Param>, Vec<Spanned<Stmt>>)>,
    hash_out_types: Vec<TypeExpr>,
}

impl SchemeEntity {
    fn key_bits(&self, env: &NumericEnv, fn_defs: &FnDefs) -> Option<f64> {
        let primary_kind = self.scheme_kinds.first().map(String::as_str);
        let mut candidates = Vec::new();
        for t in &self.key_ret_types {
            if let Some(bits) = eval_secret_key_type_bits(t, primary_kind, env) {
                candidates.push(bits);
            }
        }
        for t in &self.key_param_types {
            if let Some(bits) = eval_type_bits(t, env) {
                candidates.push(bits);
            }
        }
        for (params, body) in &self.methods {
            if let Some(bits) = scheme_method_keyspace_bits_with_fns(params, body, env, fn_defs) {
                candidates.push(bits);
            }
        }
        candidates
            .into_iter()
            .filter(|b| b.is_finite() && *b >= 0.0)
            .reduce(f64::min)
    }

    fn hash_out_bits(&self, env: &NumericEnv) -> Option<f64> {
        self.hash_out_types
            .iter()
            .filter_map(|t| eval_type_bits(t, env))
            .filter(|b| b.is_finite() && *b > 0.0)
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
    unresolved_consts: BTreeSet<String>,
}

impl UserIndex {
    fn build(items: &[Spanned<TopDecl>], env: &NumericEnv) -> Self {
        let mut idx = Self::default();
        collect_top(items, "", env, &mut idx);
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
    let t = raw.trim();
    if let Ok(v) = t.parse::<f64>()
        && v.is_finite()
    {
        return Some(v);
    }
    if let Some(v) = eval_numeric_str(t)
        && v.is_finite()
    {
        return Some(v);
    }
    if let Some(&v) = env.get(t)
        && v.is_finite()
    {
        return Some(v);
    }
    None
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

fn collect_top(items: &[Spanned<TopDecl>], prefix: &str, env: &NumericEnv, idx: &mut UserIndex) {
    for item in items {
        match &item.node {
            TopDecl::Module { name, params, body, .. } => {
                add_declared_name(idx, prefix, name);
                for p in params {
                    idx.declared.insert(p.name.clone());
                }
                let qual = join_qual(prefix, name);
                collect_top(body, &qual, env, idx);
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
                collect_top(body, &qual, env, idx);
            }
            TopDecl::Impl { body, .. } => collect_top(body, prefix, env, idx),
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
                collect_top(body, prefix, env, idx);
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
                if !env.contains_key(name) {
                    idx.unresolved_consts.insert(name.clone());
                    if !prefix.is_empty() {
                        idx.unresolved_consts.insert(format!("{prefix}.{name}"));
                    }
                }
            }
            TopDecl::SecParam { name, .. }
            | TopDecl::TypeAlias { name, .. }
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
                if matches!(mnorm.as_str(), "keygen" | "gen")
                    && let Some(rt) = ret
                {
                    scheme.key_ret_types.push(rt.clone());
                }
                if (is_hash || matches!(mnorm.as_str(), "hash" | "digest" | "h"))
                    && let Some(rt) = ret
                {
                    scheme.hash_out_types.push(rt.clone());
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
            key_bits: scheme.key_bits(env, &idx.fn_defs),
            hash_out_bits: scheme.hash_out_bits(env),
            ..ArgResolution::default()
        };
    }
    if let Some(entity) = idx.lookup_entity(trimmed) {
        return ArgResolution {
            resolved: true,
            user_defined_name: Some(trimmed.to_string()),
            deps: transitive_deps(&entity.direct_refs, idx),
            key_bits: entity.key_bits(env, &idx.fn_defs),
            hash_out_bits: entity
                .ret_type
                .as_ref()
                .and_then(|rt| eval_type_bits(rt, env))
                .filter(|b| b.is_finite() && *b > 0.0),
            ..ArgResolution::default()
        };
    }
    if idx.is_unresolved_const(trimmed) {
        return ArgResolution::default();
    }
    if let Some(&v) = env.get(trimmed)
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

fn build_numeric_env(items: &[Spanned<TopDecl>]) -> NumericEnv {
    let mut env = NumericEnv::new();
    for _ in 0..4 {
        let mut changed = false;
        collect_numeric_env(items, &mut env, &mut changed);
        if !changed {
            break;
        }
    }
    env
}

fn insert_numeric_entry(env: &mut NumericEnv, name: &str, v: f64, changed: &mut bool) {
    if v.is_finite() && env.get(name) != Some(&v) {
        env.insert(name.to_string(), v);
        *changed = true;
    }
}

fn collect_numeric_env(items: &[Spanned<TopDecl>], env: &mut NumericEnv, changed: &mut bool) {
    for item in items {
        match &item.node {
            TopDecl::Module { params, body, .. } | TopDecl::Algebra { params, body, .. } => {
                for p in params {
                    if let Some(def) = &p.default
                        && let Some(v) = eval_expr_numeric(&def.node, env)
                            .or_else(|| eval_numeric_str(&format_expr_compact(&def.node)))
                    {
                        insert_numeric_entry(env, &p.name, v, changed);
                    }
                }
                collect_numeric_env(body, env, changed);
            }
            TopDecl::Scheme { params, body, .. } => {
                for p in params {
                    if let Some(def) = &p.default
                        && let Some(v) = eval_expr_numeric(&def.node, env)
                            .or_else(|| eval_numeric_str(&format_expr_compact(&def.node)))
                    {
                        insert_numeric_entry(env, &p.name, v, changed);
                    }
                }
                collect_numeric_env(body, env, changed);
            }
            TopDecl::SecParam { name, default } => {
                if let Some(def) = default
                    && let Some(v) = eval_expr_numeric(&def.node, env)
                        .or_else(|| eval_numeric_str(&format_expr_compact(&def.node)))
                {
                    insert_numeric_entry(env, name, v, changed);
                }
            }
            TopDecl::Const { name, value, .. } => {
                if let Some(v) = eval_expr_numeric(&value.node, env)
                    .or_else(|| eval_numeric_str(&format_expr_compact(&value.node)))
                {
                    insert_numeric_entry(env, name, v, changed);
                }
            }
            _ => {}
        }
    }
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
            && let Some(bits) = scheme.key_bits(env, &idx.fn_defs)
        {
            candidates.push(bits);
        }
    }

    for desc in resolved.values() {
        if let Some(uname) = &desc.user_defined_name
            && let Some(scheme) = idx.lookup_scheme(uname)
            && let Some(bits) = scheme.key_bits(env, &idx.fn_defs)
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
                && let Some(bits) = game_keyspace_bits_with_fns(body, env, &idx.fn_defs)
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
            && let Some(bits) = scheme.key_bits(env, &idx.fn_defs)
        {
            ref_candidates.push(bits);
        }
    }
    ref_candidates.into_iter().reduce(f64::min)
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
    let mut env = build_numeric_env(items);
    if let Some(lam) = profile.lambda {
        env.insert("lambda".to_string(), lam);
    }
    if let Some(q) = profile.param_q {
        env.insert("q".to_string(), q as f64);
    }
    for (k, v) in &profile.explicit_params {
        if let Some(n) = eval_numeric_str(v)
            && n.is_finite()
        {
            env.entry(k.clone()).or_insert(n);
        }
    }
    let idx = UserIndex::build(items, &env);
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
                    desc.known_curve = Some(c);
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
                if is_crhf
                    && let Some(hb) = res.hash_out_bits
                {
                    desc.hash_out_bits = Some(desc.hash_out_bits.map_or(hb, |prev| prev.min(hb)));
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
        assert!(out.resolved["MLWE(3329,1,256,2)"].resolved);
        assert_eq!(
            out.resolved["MLWE(3329,1,256,2)"].named_params.get("q").map(String::as_str),
            Some("3329")
        );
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
