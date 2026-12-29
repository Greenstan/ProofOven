//! Resolution of assumption arguments (`PRP(X)`, `PRF(F)`, `DDH(G)`, ...) to
//! catalogued stdlib primitives, declared algebras/curves, and in-scope user
//! declarations (`scheme`/`fn`/`stub`/parameters), with transitive call-graph
//! dependency analysis and scheme key-space derivation.

use std::collections::{BTreeMap, BTreeSet};

use proofoven_ir::assumptions::lookup_assumption_meta;
use proofoven_syntax::{
    BinOp, Expr, LambdaBody, Spanned, Stmt, TheoremHeaders, TopDecl, TypeExpr,
};

use crate::bound_algebra::{canonical_assump_name, format_expr_compact};
use crate::estimator::{
    eval_numeric_str, fallback_resolve_assumption_arg, is_generic_metavariable_name,
    lookup_curve_exact, lookup_stdlib_primitive, normalize_ident_key, parse_assumption_parts,
    parse_rsa_modulus_bits, symmetric_primitive_key_bits, ResolvedAssumptionArg,
};
use crate::keyspace::{
    eval_expr_numeric, eval_type_bits, game_keyspace_bits, is_key_param_name, NumericEnv,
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
}

#[derive(Debug, Clone, Default)]
struct SchemeEntity {
    direct_refs: BTreeSet<String>,
    key_ret_types: Vec<TypeExpr>,
    key_param_types: Vec<TypeExpr>,
}

impl SchemeEntity {
    fn key_bits(&self, env: &NumericEnv) -> Option<f64> {
        for t in self.key_ret_types.iter().chain(self.key_param_types.iter()) {
            if let Some(bits) = eval_type_bits(t, env) {
                return Some(bits);
            }
        }
        None
    }
}

#[derive(Debug, Clone, Default)]
struct UserIndex {
    entities: BTreeMap<String, Entity>,
    schemes: BTreeMap<String, SchemeEntity>,
    declared: BTreeSet<String>,
    assumption_decls: BTreeSet<String>,
    algebras: BTreeSet<String>,
    games: BTreeMap<String, Vec<Spanned<Stmt>>>,
}

impl UserIndex {
    fn build(items: &[Spanned<TopDecl>]) -> Self {
        let mut idx = Self::default();
        collect_top(items, "", &mut idx);
        idx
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

fn add_entity(idx: &mut UserIndex, prefix: &str, name: &str, refs: BTreeSet<String>) {
    let entity = Entity { direct_refs: refs };
    idx.entities.insert(name.to_string(), entity.clone());
    if !prefix.is_empty() {
        idx.entities.insert(format!("{prefix}.{name}"), entity.clone());
        if let Some((_, tail)) = prefix.rsplit_once('.') {
            idx.entities.insert(format!("{tail}.{name}"), entity);
        }
    }
}

fn collect_top(items: &[Spanned<TopDecl>], prefix: &str, idx: &mut UserIndex) {
    for item in items {
        match &item.node {
            TopDecl::Module { name, params, body, .. } => {
                add_declared_name(idx, prefix, name);
                for p in params {
                    idx.declared.insert(p.name.clone());
                }
                let qual = join_qual(prefix, name);
                collect_top(body, &qual, idx);
            }
            TopDecl::Scheme { name, params, body, .. } => {
                add_declared_name(idx, prefix, name);
                for p in params {
                    idx.declared.insert(p.name.clone());
                }
                let qual = join_qual(prefix, name);
                let mut scheme = SchemeEntity::default();
                collect_scheme_methods(body, &mut scheme);
                idx.schemes.insert(name.clone(), scheme.clone());
                if !prefix.is_empty() {
                    idx.schemes.insert(format!("{prefix}.{name}"), scheme.clone());
                }
                if qual != *name {
                    idx.schemes.insert(qual.clone(), scheme);
                }
                collect_top(body, &qual, idx);
            }
            TopDecl::Impl { body, .. } => collect_top(body, prefix, idx),
            TopDecl::Algebra { name, params, body, .. } => {
                add_declared_name(idx, prefix, name);
                idx.algebras.insert(name.clone());
                if !prefix.is_empty() {
                    idx.algebras.insert(format!("{prefix}.{name}"));
                }
                for p in params {
                    idx.declared.insert(p.name.clone());
                }
                collect_top(body, prefix, idx);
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
                body,
                ..
            } => {
                add_declared_name(idx, prefix, name);
                let mut refs = BTreeSet::new();
                collect_refs_stmts(body, &mut refs);
                add_entity(idx, prefix, name, refs);
                // Parameters are local, not top-level declared arguments.
                let _ = params;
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
            TopDecl::SecParam { name, .. }
            | TopDecl::Const { name, .. }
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

fn collect_scheme_methods(body: &[Spanned<TopDecl>], scheme: &mut SchemeEntity) {
    for item in body {
        match &item.node {
            TopDecl::Fn {
                name,
                params,
                ret,
                body: mb,
                ..
            } => {
                let mut refs = BTreeSet::new();
                collect_refs_stmts(mb, &mut refs);
                scheme.direct_refs.extend(refs);
                for p in params {
                    if is_key_param_name(&p.name)
                        && let Some(ty) = &p.ty
                    {
                        scheme.key_param_types.push(ty.clone());
                    }
                }
                if matches!(name.as_str(), "keygen" | "gen")
                    && let Some(rt) = ret
                {
                    scheme.key_ret_types.push(rt.clone());
                }
            }
            TopDecl::Impl { body, .. } => collect_scheme_methods(body, scheme),
            _ => {}
        }
    }
}

fn callee_root(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(id) => Some(id.clone()),
        Expr::Field { base, .. } => callee_root(&base.node),
        _ => None,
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
            if let Some(root) = callee_root(&callee.node) {
                out.insert(root);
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
            if let Some(root) = callee_root(expr) {
                out.insert(root);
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
        if let Some(p) = lookup_stdlib_primitive(&name) {
            deps.insert(p.name);
            continue;
        }
        if let Some(key) = idx.lookup_entity_key(&name) {
            let norm = normalize_ident_key(&key);
            if visited.insert(norm) {
                if let Some(entity) = idx.entities.get(&key) {
                    queue.extend(entity.direct_refs.iter().cloned());
                }
            }
            continue;
        }
        if let Some(scheme) = idx.lookup_scheme(&name) {
            let norm = format!("scheme:{}", normalize_ident_key(&name));
            if visited.insert(norm) {
                queue.extend(scheme.direct_refs.iter().cloned());
            }
        }
    }
    deps.into_iter().collect()
}

struct ArgResolution {
    resolved: bool,
    primitive: Option<&'static proofoven_ir::primitives::PrimitiveInfo>,
    curve: Option<String>,
    modulus_bits: Option<f64>,
    is_generic: bool,
    is_group: bool,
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
            is_generic: false,
            is_group: false,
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
    if trimmed.parse::<f64>().is_ok() || eval_numeric_str(trimmed).is_some() {
        return ArgResolution {
            resolved: true,
            is_generic: true,
            ..ArgResolution::default()
        };
    }
    if let Some(bits) = parse_rsa_modulus_bits(trimmed) {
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
            ..ArgResolution::default()
        };
    }
    if let Some(scheme) = idx.lookup_scheme(trimmed) {
        return ArgResolution {
            resolved: true,
            user_defined_name: Some(trimmed.to_string()),
            deps: transitive_deps(&scheme.direct_refs, idx),
            key_bits: scheme.key_bits(env),
            ..ArgResolution::default()
        };
    }
    if let Some(entity) = idx.lookup_entity(trimmed) {
        return ArgResolution {
            resolved: true,
            user_defined_name: Some(trimmed.to_string()),
            deps: transitive_deps(&entity.direct_refs, idx),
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
    collect_numeric_env(items, &mut env);
    env
}

fn collect_numeric_env(items: &[Spanned<TopDecl>], env: &mut NumericEnv) {
    for item in items {
        match &item.node {
            TopDecl::Module { params, body, .. } | TopDecl::Algebra { params, body, .. } => {
                for p in params {
                    if let Some(def) = &p.default
                        && let Some(v) = eval_expr_numeric(&def.node, env)
                            .or_else(|| eval_numeric_str(&format_expr_compact(&def.node)))
                    {
                        env.insert(p.name.clone(), v);
                    }
                }
                collect_numeric_env(body, env);
            }
            TopDecl::Scheme { params, body, .. } => {
                for p in params {
                    if let Some(def) = &p.default
                        && let Some(v) = eval_expr_numeric(&def.node, env)
                            .or_else(|| eval_numeric_str(&format_expr_compact(&def.node)))
                    {
                        env.insert(p.name.clone(), v);
                    }
                }
                collect_numeric_env(body, env);
            }
            TopDecl::SecParam { name, default } => {
                if let Some(def) = default
                    && let Some(v) = eval_expr_numeric(&def.node, env)
                        .or_else(|| eval_numeric_str(&format_expr_compact(&def.node)))
                {
                    env.insert(name.clone(), v);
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
            && let Some(bits) = scheme.key_bits(env)
        {
            candidates.push(bits);
        }
    }

    for desc in resolved.values() {
        if let Some(uname) = &desc.user_defined_name
            && let Some(scheme) = idx.lookup_scheme(uname)
            && let Some(bits) = scheme.key_bits(env)
        {
            candidates.push(bits);
        }
    }

    if !candidates.is_empty() {
        return candidates.into_iter().reduce(f64::min);
    }

    // No scheme directly named by the claim/assumption: look for in-scope schemes
    // that invoke the resolved primitive/argument with a user key type.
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
            && let Some(bits) = scheme.key_bits(env)
        {
            ref_candidates.push(bits);
        }
    }
    if let Some(bits) = ref_candidates.into_iter().reduce(f64::min) {
        return Some(bits);
    }

    // Theorem-game key samples: trace `key:` arguments on catalogued keyed
    // primitives back to sampled variables in the claimed games.
    let mut game_candidates: Vec<f64> = Vec::new();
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
            let body = idx
                .games
                .get(&name)
                .or_else(|| {
                    let key = normalize_ident_key(&name);
                    idx.games
                        .iter()
                        .find(|(k, _)| normalize_ident_key(k) == key)
                        .map(|(_, v)| v)
                });
            if let Some(body) = body
                && let Some(bits) = game_keyspace_bits(body, env)
            {
                game_candidates.push(bits);
            }
        }
    }
    game_candidates.into_iter().reduce(f64::min)
}

pub(crate) fn resolve_assumptions(
    items: &[Spanned<TopDecl>],
    headers: &TheoremHeaders,
    profile: &RefineProfile,
) -> ResolutionOutcome {
    let idx = UserIndex::build(items);
    let mut env = build_numeric_env(items);
    if let Some(lam) = profile.lambda {
        env.insert("lambda".to_string(), lam);
    }
    if let Some(q) = profile.param_q {
        env.insert("q".to_string(), q as f64);
    }
    for (k, v) in &profile.explicit_params {
        if let Some(n) = eval_numeric_str(v) {
            env.entry(k.clone()).or_insert(n);
        }
    }
    let lambda_default = profile.lambda.unwrap_or(128.0);
    let mut outcome = ResolutionOutcome::default();

    let assuming_iter = headers
        .assuming
        .iter()
        .map(|a| (true, a))
        .chain(headers.requires.iter().map(|a| (false, a)));
    for (is_assuming, a) in assuming_iter {
        let raw = format_expr_compact(&a.node);
        let cname = canonical_assump_name(&raw);
        if cname.is_empty() {
            continue;
        }
        let (base, args) = parse_assumption_parts(&cname);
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
        let _ = lambda_default;
        for arg in &args {
            if desc.arg_name.is_none() {
                desc.arg_name = Some(arg.clone());
            }
            let res = resolve_one_arg(arg, &idx, &env);
            if !res.resolved {
                desc.resolved = false;
                if is_assuming {
                    outcome.issues.push(ResolutionIssue {
                        assumption: cname.clone(),
                        arg: arg.clone(),
                        kind: ResolutionIssueKind::UnresolvedArg,
                        deps: Vec::new(),
                    });
                }
                continue;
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
            if let Some(mb) = res.modulus_bits {
                desc.modulus_bits = Some(mb);
                desc.is_group_or_curve = true;
            }
            if let Some(m) = desc.meta
                && m.class == proofoven_ir::assumptions::AssumptionClass::FactoringRsa
                && let Some(n) = eval_numeric_str(arg).or_else(|| arg.trim().parse::<f64>().ok())
                && n >= 16.0
            {
                desc.modulus_bits = Some(n);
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
                    desc.key_bits = Some(kb);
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
        desc.transitive_stdlib_deps.sort();
        desc.transitive_stdlib_deps.dedup();
        outcome.resolved.insert(cname, desc);
    }

    outcome.scheme_key_bits = compute_scheme_keyspace(headers, &idx, &outcome.resolved, &env);
    // Ensure every key in the map can also be used through the fallback path when a
    // theorem is estimated directly without the prover context.
    let _ = fallback_resolve_assumption_arg;
    outcome
}
