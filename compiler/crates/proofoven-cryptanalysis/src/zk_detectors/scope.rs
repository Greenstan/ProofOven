//! `UnderConstrainedCircuitDetector` entry points and lexical module scoping.

use super::analyze::analyze_circuit;
use super::ast_utils::collect_proto_stmts_as_stmts;
use super::field_fp::{detect_circuit_prime_checked, eval_const_bigint};
use super::{ZkFinding, ZkUniquenessCertificate};
use num_bigint::BigInt;
use proofoven_ir::TypedIr;
use proofoven_solver::is_prime_bigint;
use proofoven_syntax::*;
use std::collections::BTreeMap;

/// 3-tier AC4-style F_p + SAT dual-witness detector for under-constrained & inconsistent
/// ZK circuits (`zk_tx`, `@circuit` functions, and ZK circuit protocols).
#[derive(Debug, Default, Clone)]
pub struct UnderConstrainedCircuitDetector;

/// Lexical scope state carried while traversing `.oven` declarations so nested
/// `module` constants, `MODULUS_P` primes, `type` aliases, and helper functions
/// never leak across sibling or outer scopes (`DS:EXT-GW5-40`, `DS:EXT-GW5-70`,
/// `DS:EXT-GW5-93`, `Kimi:RT-1-44`).
#[derive(Clone)]
struct ZkLexicalScope<'a> {
    consts: BTreeMap<String, Expr>,
    user_fns: BTreeMap<String, (Vec<String>, &'a [Spanned<Stmt>])>,
    type_aliases: BTreeMap<String, TypeExpr>,
    prime: Option<BigInt>,
    prime_err: Option<String>,
}

impl UnderConstrainedCircuitDetector {
    pub fn new() -> Self {
        Self
    }

    /// Analyze all `zk_tx`, circuit `fn`, and circuit `protocol` declarations in `source` and `ir`.
    pub fn analyze(&self, source: &SourceFile, ir: &TypedIr) -> Vec<ZkFinding> {
        self.analyze_with_certificates(source, ir).0
    }

    /// Analyze all circuit declarations and also return any Tier 3 LRAT-certified uniqueness
    /// certificates produced on boolean/bit-decomposition gadgets.
    pub fn analyze_with_certificates(
        &self,
        source: &SourceFile,
        ir: &TypedIr,
    ) -> (Vec<ZkFinding>, Vec<ZkUniquenessCertificate>) {
        let mut findings = Vec::new();
        let mut certificates = Vec::new();
        let items = if source.items.is_empty() {
            &ir.ast.items
        } else {
            &source.items
        };

        let mut qualified_fns: BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])> = BTreeMap::new();
        let mut qualified_aliases: BTreeMap<String, TypeExpr> = BTreeMap::new();
        collect_qualified_items(items, &[], &mut qualified_fns, &mut qualified_aliases);

        let root_scope = ZkLexicalScope {
            consts: BTreeMap::new(),
            user_fns: qualified_fns,
            type_aliases: BTreeMap::new(),
            prime: None,
            prime_err: None,
        };
        analyze_decls_scoped(
            items,
            &root_scope,
            &qualified_aliases,
            &mut findings,
            &mut certificates,
        );

        (findings, certificates)
    }
}

fn collect_qualified_items<'a>(
    items: &'a [Spanned<TopDecl>],
    prefix: &[String],
    qualified_fns: &mut BTreeMap<String, (Vec<String>, &'a [Spanned<Stmt>])>,
    qualified_aliases: &mut BTreeMap<String, TypeExpr>,
) {
    for d in items {
        match &d.node {
            TopDecl::Fn {
                name, params, body, ..
            } if !prefix.is_empty() => {
                let qname = format!("{}.{name}", prefix.join(".")).to_ascii_lowercase();
                qualified_fns.insert(
                    qname,
                    (params.iter().map(|p| p.name.clone()).collect(), body.as_slice()),
                );
            }
            TopDecl::TypeAlias {
                name,
                target: Some(ty),
                ..
            } if !prefix.is_empty() => {
                let qname = format!("{}.{name}", prefix.join("."));
                qualified_aliases.insert(qname, ty.clone());
            }
            TopDecl::Module { name, body, .. }
            | TopDecl::Algebra { name, body, .. }
            | TopDecl::Scheme { name, body, .. } => {
                let mut next_prefix = prefix.to_vec();
                next_prefix.push(name.clone());
                collect_qualified_items(body, &next_prefix, qualified_fns, qualified_aliases);
            }
            _ => {}
        }
    }
}

fn build_direct_scope<'a>(
    items: &'a [Spanned<TopDecl>],
    parent: &ZkLexicalScope<'a>,
) -> ZkLexicalScope<'a> {
    let mut consts = parent.consts.clone();
    let mut user_fns = parent.user_fns.clone();
    let mut type_aliases = parent.type_aliases.clone();
    let mut direct_prime: Option<(BigInt, String)> = None;
    let mut direct_prime_err: Option<String> = None;

    for d in items {
        match &d.node {
            TopDecl::Const { name, value, .. } => {
                consts.insert(name.clone(), value.node.clone());
                let upper = name.to_ascii_uppercase();
                if matches!(
                    upper.as_str(),
                    "FIELD_PRIME" | "ZK_PRIME" | "PRIME_MODULUS" | "MODULUS_P"
                ) && direct_prime_err.is_none()
                {
                    match eval_const_bigint(&value.node) {
                        Some(cand) if cand >= BigInt::from(2u32) && is_prime_bigint(&cand) => {
                            let conflict = match &direct_prime {
                                Some((prev, prev_name)) if *prev != cand => Some(format!(
                                    "conflicting modulus declarations in scope: `{prev_name}` = {prev} vs `{name}` = {cand}"
                                )),
                                _ => None,
                            };
                            if let Some(msg) = conflict {
                                direct_prime = None;
                                direct_prime_err = Some(msg);
                            } else if direct_prime.is_none() {
                                direct_prime = Some((cand, name.clone()));
                            }
                        }
                        Some(cand) => {
                            direct_prime = None;
                            direct_prime_err = Some(format!(
                                "declared `{name}` = {cand} is not a prime >= 2"
                            ));
                        }
                        None => {
                            direct_prime = None;
                            direct_prime_err = Some(format!(
                                "declared `{name}` could not be evaluated to an integer"
                            ));
                        }
                    }
                }
            }
            TopDecl::Fn {
                name, params, body, ..
            } => {
                user_fns.insert(
                    name.to_ascii_lowercase(),
                    (params.iter().map(|p| p.name.clone()).collect(), body.as_slice()),
                );
            }
            TopDecl::TypeAlias {
                name,
                target: Some(ty),
                ..
            } => {
                type_aliases.insert(name.clone(), ty.clone());
            }
            _ => {}
        }
    }

    let (prime, prime_err) = if direct_prime_err.is_some() || direct_prime.is_some() {
        (direct_prime.map(|(p, _)| p), direct_prime_err)
    } else {
        (parent.prime.clone(), parent.prime_err.clone())
    };

    ZkLexicalScope {
        consts,
        user_fns,
        type_aliases,
        prime,
        prime_err,
    }
}

fn is_bool_return_type(ret: &Option<TypeExpr>) -> bool {
    match ret {
        None => true,
        Some(TypeExpr::Named { path, .. }) => path
            .last()
            .is_some_and(|s| s.eq_ignore_ascii_case("bool")),
        _ => false,
    }
}

fn analyze_decls_scoped<'a>(
    items: &'a [Spanned<TopDecl>],
    parent_scope: &ZkLexicalScope<'a>,
    qualified_aliases: &BTreeMap<String, TypeExpr>,
    findings: &mut Vec<ZkFinding>,
    certificates: &mut Vec<ZkUniquenessCertificate>,
) {
    let scope = build_direct_scope(items, parent_scope);

    for decl in items {
        match &decl.node {
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => {
                analyze_decls_scoped(body, &scope, qualified_aliases, findings, certificates);
            }
            TopDecl::Assumption { games, .. } => {
                analyze_decls_scoped(games, &scope, qualified_aliases, findings, certificates);
            }
            TopDecl::ZkTx {
                attrs,
                name,
                public_params,
                private_params,
                state,
                requires,
            } => {
                let pub_names: Vec<String> =
                    public_params.iter().map(|p| p.name.clone()).collect();
                let priv_names: Vec<String> =
                    private_params.iter().map(|p| p.name.clone()).collect();
                match detect_circuit_prime_checked(
                    attrs,
                    state,
                    public_params,
                    private_params,
                    None,
                    &scope.type_aliases,
                    qualified_aliases,
                    scope.prime.as_ref(),
                    &scope.prime_err,
                ) {
                    Ok((prime, explicit_prime)) => analyze_circuit(
                        name,
                        &pub_names,
                        &priv_names,
                        requires,
                        false,
                        &prime,
                        explicit_prime,
                        &scope.consts,
                        &scope.user_fns,
                        findings,
                        certificates,
                    ),
                    Err(err) => findings.push(invalid_modulus_finding(name, &err)),
                }
            }
            TopDecl::Fn {
                attrs,
                name,
                params,
                ret,
                body,
                ..
            } if is_circuit_fn(attrs, ret) => {
                let (pub_names, priv_names) = partition_fn_circuit_params(params);
                let bool_ret = is_bool_return_type(ret);
                match detect_circuit_prime_checked(
                    attrs,
                    &[],
                    params,
                    &[],
                    ret.as_ref(),
                    &scope.type_aliases,
                    qualified_aliases,
                    scope.prime.as_ref(),
                    &scope.prime_err,
                ) {
                    Ok((prime, explicit_prime)) => analyze_circuit(
                        name,
                        &pub_names,
                        &priv_names,
                        body,
                        bool_ret,
                        &prime,
                        explicit_prime,
                        &scope.consts,
                        &scope.user_fns,
                        findings,
                        certificates,
                    ),
                    Err(err) => findings.push(invalid_modulus_finding(name, &err)),
                }
            }
            TopDecl::Protocol {
                attrs,
                name,
                params,
                body,
                ..
            } if is_circuit_proto(attrs) => {
                let (pub_names, priv_names) = partition_fn_circuit_params(params);
                let mut stmts = Vec::new();
                collect_proto_stmts_as_stmts(body, &mut stmts);
                match detect_circuit_prime_checked(
                    attrs,
                    &[],
                    params,
                    &[],
                    None,
                    &scope.type_aliases,
                    qualified_aliases,
                    scope.prime.as_ref(),
                    &scope.prime_err,
                ) {
                    Ok((prime, explicit_prime)) => analyze_circuit(
                        name,
                        &pub_names,
                        &priv_names,
                        &stmts,
                        false,
                        &prime,
                        explicit_prime,
                        &scope.consts,
                        &scope.user_fns,
                        findings,
                        certificates,
                    ),
                    Err(err) => findings.push(invalid_modulus_finding(name, &err)),
                }
            }
            _ => {}
        }
    }
}

fn invalid_modulus_finding(target: &str, err: &str) -> ZkFinding {
    ZkFinding {
        code: "E_ZK_INVALID_MODULUS".to_string(),
        severity: "error".to_string(),
        target: target.to_string(),
        witness_var: "prime".to_string(),
        message: format!("Circuit `{target}` declares an invalid field modulus: {err}."),
        counterexample: None,
        repair_hint: "Specify a prime modulus `p >= 2` (e.g., `2`, `65537`, BN254, or BLS12-381 scalar field prime).".to_string(),
    }
}

pub(super) fn resolve_type_alias<'a>(
    ty: &'a TypeExpr,
    local_aliases: &'a BTreeMap<String, TypeExpr>,
    qualified_aliases: &'a BTreeMap<String, TypeExpr>,
    depth: usize,
) -> &'a TypeExpr {
    if depth == 0 {
        return ty;
    }
    if let TypeExpr::Named { path, args } = ty {
        if args.is_empty() {
            if path.len() == 1 {
                if let Some(target) = local_aliases.get(&path[0]) {
                    return resolve_type_alias(target, local_aliases, qualified_aliases, depth - 1);
                }
            } else if path.len() > 1 {
                let qname = path.join(".");
                if let Some(target) = qualified_aliases.get(&qname) {
                    return resolve_type_alias(target, local_aliases, qualified_aliases, depth - 1);
                }
            }
        }
    }
    ty
}


fn is_circuit_fn(attrs: &[Attr], ret: &Option<TypeExpr>) -> bool {
    if attrs.iter().any(|a| {
        matches!(
            a.name.to_ascii_lowercase().as_str(),
            "circuit" | "zk" | "r1cs" | "plonk" | "zk_circuit"
        )
    }) {
        return true;
    }
    matches!(ret, Some(TypeExpr::Circuit { .. }))
}

fn is_circuit_proto(attrs: &[Attr]) -> bool {
    attrs.iter().any(|a| {
        matches!(
            a.name.to_ascii_lowercase().as_str(),
            "circuit" | "zk_circuit" | "r1cs" | "plonk"
        )
    })
}

/// Partition parameters of `@circuit fn` / `@circuit protocol`.
/// Explicit `Public<T>` / `Private<T>` / `Witness<T>` / `Secret<T>` qualifiers win;
/// unqualified parameters fail closed as private witnesses rather than silently becoming public.
fn partition_fn_circuit_params(params: &[Param]) -> (Vec<String>, Vec<String>) {
    let mut public_names = Vec::new();
    let mut private_names = Vec::new();

    for p in params {
        let lower = p.name.to_ascii_lowercase();
        let ty_is_private = p.ty.as_ref().is_some_and(type_mentions_private);
        let ty_is_public = p.ty.as_ref().is_some_and(type_mentions_public);

        if ty_is_public {
            public_names.push(p.name.clone());
        } else if ty_is_private {
            private_names.push(p.name.clone());
        } else if lower.starts_with("pub_") || lower == "public_input" {
            public_names.push(p.name.clone());
        } else {
            private_names.push(p.name.clone());
        }
    }

    (public_names, private_names)
}

fn type_mentions_private(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { path, .. } => path.iter().any(|seg| {
            let l = seg.to_ascii_lowercase();
            l.contains("private") || l.contains("witness") || l.contains("secret")
        }),
        _ => false,
    }
}

fn type_mentions_public(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { path, .. } => path.iter().any(|seg| {
            let l = seg.to_ascii_lowercase();
            l.contains("public")
        }),
        _ => false,
    }
}
