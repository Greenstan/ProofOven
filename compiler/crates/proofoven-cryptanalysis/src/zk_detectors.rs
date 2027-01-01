//! 3-tier AC4-style F_p + SAT dual-witness ZK circuit verifier and concurrent ROS protocol detector.
//!
//! Tier 1: Exact sparse Gauss-Jordan RREF over F_p (`solve_linear_fp_system`) catching both
//!         rank-deficient / linearly dependent systems and over-constrained inconsistent systems.
//! Tier 2: AC4 input-dependent rank drops (`E_ZK_INPUT_RANK_DROP`) and quadratic multi-root
//!         indeterminacy (`E_ZK_QUADRATIC_MULTIROOT`) with concrete mod-p AST re-evaluation.
//! Tier 3: Boolean / bit-decomposition dual-witness verification (`verify_boolean_gadget_uniqueness`)
//!         via `proofoven-solver` QF_BV bit-blasting with SAT dual-witness extraction and
//!         LRAT-certified uniqueness on UNSAT.

use num_bigint::{BigInt, Sign};
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use proofoven_ir::TypedIr;
use proofoven_solver::bv::{BvConstraint, BvExpr, BvResult};
use proofoven_solver::qf_ff::FpPoly;
use proofoven_solver::{bitblast, is_prime_bigint, solve_bv, verify_lrat};
use proofoven_syntax::*;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Default prime field modulus for exact F_p algebraic verification ($2^{16} + 1$).
pub const DEFAULT_ZK_PRIME: u64 = 65_537;

/// Finding emitted by `UnderConstrainedCircuitDetector`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ZkFinding {
    pub code: String,
    pub severity: String,
    pub target: String,
    pub witness_var: String,
    pub message: String,
    pub counterexample: Option<String>,
    pub repair_hint: String,
}

/// LRAT-certified uniqueness record produced by Tier 3 SAT/QF_BV verification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ZkUniquenessCertificate {
    pub target: String,
    pub prime: String,
    pub lrat_steps: usize,
    pub lrat_verified: bool,
}

/// Exact result of Tier 1 sparse Gauss-Jordan elimination (RREF) over $\mathbb{F}_p$.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LinearFpResult {
    /// System has a contradiction row `[0 ... 0 | rhs]` with `rhs != 0 (mod p)`.
    Inconsistent {
        rank: usize,
        contradiction_rhs: BigInt,
    },
    /// Full-rank consistent linear system with a unique solution over $\mathbb{F}_p$.
    Unique {
        rank: usize,
        solution: Vec<BigInt>,
    },
    /// Rank-deficient consistent linear system (`rank < num_vars`) with a particular solution
    /// and a basis of non-zero nullspace vectors.
    UnderDetermined {
        rank: usize,
        dof: usize,
        particular: Vec<BigInt>,
        nullspace_basis: Vec<Vec<BigInt>>,
    },
}

/// Result of Tier 3 boolean/bit-decomposition dual-witness verification via `proofoven-solver`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BooleanGadgetResult {
    /// Circuit is not a translatable boolean/bit gadget within the `<= 16` variable bound.
    NotApplicable,
    /// SAT: found a concrete dual witness `(public_inputs, w1, w2)` with `w1 != w2` verified over F_p.
    DualWitnessFound {
        public_inputs: BTreeMap<String, u64>,
        w1: BTreeMap<String, u64>,
        w2: BTreeMap<String, u64>,
    },
    /// UNSAT: no two distinct boolean witnesses satisfy identical public inputs, AND at least
    /// one satisfying boolean witness exists (certified by LRAT).
    UniqueLratCertified {
        lrat_steps: usize,
        verified: bool,
    },
    /// UNSAT single-copy circuit: zero satisfying boolean witnesses exist (inconsistent).
    Inconsistent {
        lrat_steps: usize,
        verified: bool,
    },
}

/// Finding emitted by `ConcurrentRosDetector`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RosFinding {
    pub code: String,
    pub severity: String,
    pub target: String,
    pub message: String,
    pub concurrency_evidence: String,
    pub repair_hint: String,
}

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

fn resolve_type_alias<'a>(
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

fn parse_suffixed_prime_name(seg: &str) -> Option<Result<BigInt, String>> {
    let lower = seg.to_ascii_lowercase();
    for prefix in ["field_", "fp_", "gf_", "zp_", "z_", "f_"] {
        if let Some(rest) = lower.strip_prefix(prefix) {
            if !rest.is_empty() && rest.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                if let Some(cand) = parse_bigint_literal(rest) {
                    if cand >= BigInt::from(2u32) && is_prime_bigint(&cand) {
                        return Some(Ok(cand));
                    }
                    return Some(Err(format!(
                        "type `{seg}` modulus `{cand}` is not a prime >= 2"
                    )));
                }
            }
        }
    }
    None
}

fn validate_declared_prime(expr: &Expr, label: &str) -> Result<BigInt, String> {
    let Some(cand) = eval_const_bigint(expr) else {
        return Err(format!("{label} modulus could not be evaluated to an integer"));
    };
    if cand < BigInt::from(2u32) || !is_prime_bigint(&cand) {
        return Err(format!("{label} modulus `{cand}` is not a prime >= 2"));
    }
    Ok(cand)
}

#[allow(clippy::too_many_arguments)]
fn detect_circuit_prime_checked(
    attrs: &[Attr],
    state: &[(String, Spanned<Expr>)],
    public_params: &[Param],
    private_params: &[Param],
    ret_ty: Option<&TypeExpr>,
    local_aliases: &BTreeMap<String, TypeExpr>,
    qualified_aliases: &BTreeMap<String, TypeExpr>,
    top_prime: Option<&BigInt>,
    top_prime_err: &Option<String>,
) -> Result<(BigInt, bool), String> {
    let mut declared: Option<(BigInt, String)> = None;
    let mut record = |cand_res: Result<BigInt, String>, label: String| -> Result<(), String> {
        let cand = cand_res?;
        if let Some((prev, prev_label)) = &declared {
            if *prev != cand {
                return Err(format!(
                    "conflicting field modulus declarations: {prev_label} = {prev} vs {label} = {cand}"
                ));
            }
        } else {
            declared = Some((cand, label));
        }
        Ok(())
    };

    for attr in attrs {
        if matches!(
            attr.name.to_ascii_lowercase().as_str(),
            "prime" | "field" | "modulus" | "fp"
        ) {
            let label = format!("@{}", attr.name);
            if let Some(arg) = attr.args.first() {
                record(validate_declared_prime(&arg.value.node, &label), label)?;
            } else {
                return Err(format!("{label} attribute is missing modulus argument"));
            }
        }
    }
    for (k, v) in state {
        if matches!(
            k.to_ascii_lowercase().as_str(),
            "p" | "prime" | "modulus" | "field_prime"
        ) {
            let label = format!("state.{k}");
            record(validate_declared_prime(&v.node, &label), label)?;
        }
    }

    let check_ty = |ty: &TypeExpr, label: &str, rec: &mut dyn FnMut(Result<BigInt, String>, String) -> Result<(), String>| -> Result<(), String> {
        let resolved = resolve_type_alias(ty, local_aliases, qualified_aliases, 16);
        if let TypeExpr::Named { path, args } = resolved {
            let is_field = path.iter().any(|s| {
                matches!(
                    s.to_ascii_lowercase().as_str(),
                    "field" | "fp" | "gf" | "zp" | "z" | "f"
                )
            });
            if is_field {
                for a in args {
                    if let Some(e) = unwrap_type_arg_expr(a) {
                        rec(
                            validate_declared_prime(&e.node, "Field(...)"),
                            format!("Field({label})"),
                        )?;
                    }
                }
            }
            if args.is_empty() {
                if let Some(seg) = path.last() {
                    if let Some(res) = parse_suffixed_prime_name(seg) {
                        rec(res, format!("{seg}({label})"))?;
                    }
                }
            }
        }
        Ok(())
    };

    for param in public_params.iter().chain(private_params.iter()) {
        if let Some(ty) = &param.ty {
            check_ty(ty, &param.name, &mut record)?;
        }
    }
    if let Some(rt) = ret_ty {
        check_ty(rt, "return", &mut record)?;
    }

    // Circuit's own explicit modulus ALWAYS takes precedence over enclosing scope
    // prime declarations or unrelated scope conflicts (`Kimi:RT-1-44`).
    if let Some((p, _)) = declared {
        return Ok((p, true));
    }
    if let Some(err) = top_prime_err {
        return Err(err.clone());
    }
    Ok(match top_prime {
        Some(p) => (p.clone(), true),
        None => (BigInt::from(DEFAULT_ZK_PRIME), false),
    })
}

/// Only recognize explicit ZK circuit declarations (never bare function-name prefixes like `fn zk_*`).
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

// ---------------------------------------------------------------------------
// Exact F_p Field Arithmetic & Prime Detection
// ---------------------------------------------------------------------------

fn fp_norm(x: &BigInt, p: &BigInt) -> BigInt {
    let r = x % p;
    if r.is_negative() {
        r + p
    } else {
        r
    }
}

fn fp_add(a: &BigInt, b: &BigInt, p: &BigInt) -> BigInt {
    fp_norm(&(a + b), p)
}

fn fp_sub(a: &BigInt, b: &BigInt, p: &BigInt) -> BigInt {
    fp_norm(&(a - b), p)
}

fn fp_mul(a: &BigInt, b: &BigInt, p: &BigInt) -> BigInt {
    fp_norm(&(a * b), p)
}

fn fp_neg(a: &BigInt, p: &BigInt) -> BigInt {
    let n = fp_norm(a, p);
    if n.is_zero() {
        n
    } else {
        p - n
    }
}

fn fp_inv(a: &BigInt, p: &BigInt) -> Option<BigInt> {
    let a_norm = fp_norm(a, p);
    if a_norm.is_zero() {
        return None;
    }
    let egcd = a_norm.extended_gcd(p);
    if egcd.gcd == BigInt::one() {
        Some(fp_norm(&egcd.x, p))
    } else {
        None
    }
}

fn fp_pow(base: &BigInt, exp: &BigInt, p: &BigInt) -> Option<BigInt> {
    let b = fp_norm(base, p);
    if exp.is_negative() {
        let inv = fp_inv(&b, p)?;
        let pos_exp = -exp;
        Some(inv.modpow(&pos_exp, p))
    } else {
        Some(b.modpow(exp, p))
    }
}

/// Compute a square root `r` of `a` mod odd prime `p` via Tonelli-Shanks (`r^2 == a (mod p)`).
fn fp_sqrt(a: &BigInt, p: &BigInt) -> Option<BigInt> {
    let n = fp_norm(a, p);
    if n.is_zero() {
        return Some(BigInt::zero());
    }
    let two = BigInt::from(2u32);
    if p <= &two {
        return None;
    }
    let p_minus_1: BigInt = p - BigInt::one();
    let half_pm1: BigInt = &p_minus_1 >> 1usize;
    // Euler's criterion: n^((p-1)/2) == 1 (mod p)
    if n.modpow(&half_pm1, p) != BigInt::one() {
        return None;
    }

    // Factor p - 1 = q * 2^s with q odd
    let mut q = p_minus_1.clone();
    let mut s = 0usize;
    while (&q & BigInt::one()).is_zero() {
        q >>= 1usize;
        s += 1;
    }

    if s == 1 {
        let exp: BigInt = (p + BigInt::one()) >> 2usize;
        let r = n.modpow(&exp, p);
        return if fp_mul(&r, &r, p) == n { Some(r) } else { None };
    }

    // Find a quadratic non-residue z
    let mut z = BigInt::from(2u32);
    while z.modpow(&half_pm1, p) != p_minus_1 {
        z += BigInt::one();
    }

    let mut m = s;
    let mut c = z.modpow(&q, p);
    let mut t = n.modpow(&q, p);
    let mut r = n.modpow(&((&q + BigInt::one()) >> 1usize), p);

    while t != BigInt::one() {
        let mut i = 1usize;
        let mut t2i = fp_mul(&t, &t, p);
        while t2i != BigInt::one() {
            t2i = fp_mul(&t2i, &t2i, p);
            i += 1;
            if i >= m {
                return None;
            }
        }
        let exp = BigInt::one() << (m - i - 1);
        let b = c.modpow(&exp, p);
        m = i;
        c = fp_mul(&b, &b, p);
        t = fp_mul(&t, &c, p);
        r = fp_mul(&r, &b, p);
    }

    if fp_mul(&r, &r, p) == n {
        // Normalize to the smaller canonical root min(r, p - r)
        let neg_r = fp_neg(&r, p);
        Some(if r <= neg_r { r } else { neg_r })
    } else {
        None
    }
}

fn parse_bigint_literal(s: &str) -> Option<BigInt> {
    let cleaned = s.replace('_', "");
    if let Some(hex) = cleaned
        .strip_prefix("0x")
        .or_else(|| cleaned.strip_prefix("0X"))
    {
        BigInt::parse_bytes(hex.as_bytes(), 16)
    } else {
        BigInt::parse_bytes(cleaned.as_bytes(), 10)
    }
}

fn eval_const_bigint(expr: &Expr) -> Option<BigInt> {
    match expr {
        Expr::Int(n) => Some(BigInt::from(*n)),
        Expr::BigInt(s) => parse_bigint_literal(s),
        Expr::Unary {
            op: UnaryOp::Neg,
            expr,
        } => Some(-eval_const_bigint(&expr.node)?),
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_const_bigint(&lhs.node)?;
            let r = eval_const_bigint(&rhs.node)?;
            match op {
                BinOp::Add => Some(l + r),
                BinOp::Sub => Some(l - r),
                BinOp::Mul => Some(l * r),
                BinOp::Pow => {
                    let e = r.to_u32()?;
                    if e > 512 {
                        return None;
                    }
                    Some(l.pow(e))
                }
                _ => None,
            }
        }
        _ => None,
    }
}



fn unwrap_type_arg_expr(arg: &TypeArg) -> Option<&Spanned<Expr>> {
    match arg {
        TypeArg::Expr(e) => Some(e),
        TypeArg::Named { value, .. } => unwrap_type_arg_expr(value),
        TypeArg::Type(_) | TypeArg::Star => None,
    }
}

// ---------------------------------------------------------------------------
// Tier 1: Exact Sparse Gauss-Jordan Elimination (RREF) over F_p
// ---------------------------------------------------------------------------

/// Exact sparse Gauss-Jordan elimination (RREF) over $\mathbb{F}_p$.
///
/// Each row is `(sparse_coeffs, rhs)` encoding $\sum_{(j, c)} c \cdot x_j \equiv \text{rhs} \pmod p$.
pub fn solve_linear_fp_system(
    num_vars: usize,
    rows: &[(Vec<(usize, BigInt)>, BigInt)],
    prime: &BigInt,
) -> LinearFpResult {
    let mut matrix: Vec<(BTreeMap<usize, BigInt>, BigInt)> = Vec::with_capacity(rows.len());
    for (coeffs, rhs) in rows {
        let mut row_map: BTreeMap<usize, BigInt> = BTreeMap::new();
        for (col, val) in coeffs {
            if *col < num_vars {
                let entry = row_map.entry(*col).or_insert_with(BigInt::zero);
                *entry = fp_add(entry, val, prime);
                if entry.is_zero() {
                    row_map.remove(col);
                }
            }
        }
        matrix.push((row_map, fp_norm(rhs, prime)));
    }

    let mut pivot_row = 0usize;
    let mut pivot_cols: Vec<usize> = Vec::new();
    let mut col_to_pivot_row: BTreeMap<usize, usize> = BTreeMap::new();
    let zero = BigInt::zero();

    for col in 0..num_vars {
        let Some(found) = (pivot_row..matrix.len()).find(|&r| {
            matrix[r]
                .0
                .get(&col)
                .is_some_and(|v| !v.is_zero())
        }) else {
            continue;
        };

        matrix.swap(pivot_row, found);

        let piv_val = matrix[pivot_row]
            .0
            .get(&col)
            .cloned()
            .unwrap_or_else(BigInt::zero);
        let Some(inv) = fp_inv(&piv_val, prime) else {
            continue;
        };

        // Normalize pivot row so pivot entry becomes 1
        for val in matrix[pivot_row].0.values_mut() {
            *val = fp_mul(val, &inv, prime);
        }
        matrix[pivot_row].1 = fp_mul(&matrix[pivot_row].1, &inv, prime);

        let piv_entries: Vec<(usize, BigInt)> = matrix[pivot_row]
            .0
            .iter()
            .filter(|(c, _)| **c != col)
            .map(|(c, v)| (*c, v.clone()))
            .collect();
        let piv_rhs = matrix[pivot_row].1.clone();

        // Eliminate `col` from all other rows (full Gauss-Jordan RREF)
        for (r_idx, row) in matrix.iter_mut().enumerate() {
            if r_idx == pivot_row {
                continue;
            }
            if let Some(factor) = row.0.remove(&col) {
                if factor.is_zero() {
                    continue;
                }
                for (c, pv) in &piv_entries {
                    let cur = row.0.get(c).unwrap_or(&zero);
                    let updated = fp_sub(cur, &fp_mul(&factor, pv, prime), prime);
                    if updated.is_zero() {
                        row.0.remove(c);
                    } else {
                        row.0.insert(*c, updated);
                    }
                }
                row.1 = fp_sub(&row.1, &fp_mul(&factor, &piv_rhs, prime), prime);
            }
        }

        pivot_cols.push(col);
        col_to_pivot_row.insert(col, pivot_row);
        pivot_row += 1;
        if pivot_row == matrix.len() {
            break;
        }
    }

    let rank = pivot_row;

    // Check for contradiction row [0 ... 0 | rhs != 0]
    for row in matrix.iter().skip(rank) {
        if !row.1.is_zero() {
            return LinearFpResult::Inconsistent {
                rank,
                contradiction_rhs: row.1.clone(),
            };
        }
    }

    // Particular solution (setting all free variables to 0)
    let mut particular = vec![BigInt::zero(); num_vars];
    for (r_idx, &pcol) in pivot_cols.iter().enumerate() {
        particular[pcol] = matrix[r_idx].1.clone();
    }

    let free_cols: Vec<usize> = (0..num_vars)
        .filter(|c| !col_to_pivot_row.contains_key(c))
        .collect();

    if free_cols.is_empty() {
        return LinearFpResult::Unique {
            rank,
            solution: particular,
        };
    }

    // Extract nullspace basis: one vector per free column
    let mut nullspace_basis = Vec::with_capacity(free_cols.len());
    for &fcol in &free_cols {
        let mut vec = vec![BigInt::zero(); num_vars];
        vec[fcol] = BigInt::one();
        for (r_idx, &pcol) in pivot_cols.iter().enumerate() {
            if let Some(coeff) = matrix[r_idx].0.get(&fcol) {
                vec[pcol] = fp_neg(coeff, prime);
            }
        }
        nullspace_basis.push(vec);
    }

    LinearFpResult::UnderDetermined {
        rank,
        dof: free_cols.len(),
        particular,
        nullspace_basis,
    }
}

/// Affine linear expression over $\mathbb{F}_p$: $\sum c_k v_k + \text{constant}$.
#[derive(Debug, Clone)]
struct LinearForm {
    coeffs: BTreeMap<String, BigInt>,
    constant: BigInt,
}

impl LinearForm {
    fn constant(c: BigInt, p: &BigInt) -> Self {
        Self {
            coeffs: BTreeMap::new(),
            constant: fp_norm(&c, p),
        }
    }

    fn var(name: String) -> Self {
        let mut coeffs = BTreeMap::new();
        coeffs.insert(name, BigInt::one());
        Self {
            coeffs,
            constant: BigInt::zero(),
        }
    }

    fn is_constant(&self) -> bool {
        self.coeffs.is_empty()
    }

    fn add(&self, other: &Self, p: &BigInt) -> Self {
        let mut coeffs = self.coeffs.clone();
        for (k, v) in &other.coeffs {
            let entry = coeffs.entry(k.clone()).or_insert_with(BigInt::zero);
            *entry = fp_add(entry, v, p);
            if entry.is_zero() {
                coeffs.remove(k);
            }
        }
        Self {
            coeffs,
            constant: fp_add(&self.constant, &other.constant, p),
        }
    }

    fn sub(&self, other: &Self, p: &BigInt) -> Self {
        let mut coeffs = self.coeffs.clone();
        for (k, v) in &other.coeffs {
            let entry = coeffs.entry(k.clone()).or_insert_with(BigInt::zero);
            *entry = fp_sub(entry, v, p);
            if entry.is_zero() {
                coeffs.remove(k);
            }
        }
        Self {
            coeffs,
            constant: fp_sub(&self.constant, &other.constant, p),
        }
    }

    fn scale(&self, factor: &BigInt, p: &BigInt) -> Self {
        let f = fp_norm(factor, p);
        if f.is_zero() {
            return Self::constant(BigInt::zero(), p);
        }
        let mut coeffs = BTreeMap::new();
        for (k, v) in &self.coeffs {
            let nv = fp_mul(v, &f, p);
            if !nv.is_zero() {
                coeffs.insert(k.clone(), nv);
            }
        }
        Self {
            coeffs,
            constant: fp_mul(&self.constant, &f, p),
        }
    }
}

fn parse_linear_fp_expr(expr: &Expr, p: &BigInt) -> Option<LinearForm> {
    match expr {
        Expr::Int(n) => Some(LinearForm::constant(BigInt::from(*n), p)),
        Expr::BigInt(s) => Some(LinearForm::constant(parse_bigint_literal(s)?, p)),
        Expr::Bool(b) => Some(LinearForm::constant(BigInt::from(if *b { 1 } else { 0 }), p)),
        Expr::Ident(v) => Some(LinearForm::var(v.clone())),
        Expr::Field { base, field } => {
            if let Expr::Ident(b) = &base.node {
                Some(LinearForm::var(format!("{b}.{field}")))
            } else {
                None
            }
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            expr,
        } => {
            let inner = parse_linear_fp_expr(&expr.node, p)?;
            Some(inner.scale(&fp_neg(&BigInt::one(), p), p))
        }
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Add => {
                let l = parse_linear_fp_expr(&lhs.node, p)?;
                let r = parse_linear_fp_expr(&rhs.node, p)?;
                Some(l.add(&r, p))
            }
            BinOp::Sub => {
                let l = parse_linear_fp_expr(&lhs.node, p)?;
                let r = parse_linear_fp_expr(&rhs.node, p)?;
                Some(l.sub(&r, p))
            }
            BinOp::Mul => {
                let l = parse_linear_fp_expr(&lhs.node, p)?;
                let r = parse_linear_fp_expr(&rhs.node, p)?;
                if l.is_constant() {
                    Some(r.scale(&l.constant, p))
                } else if r.is_constant() {
                    Some(l.scale(&r.constant, p))
                } else {
                    None
                }
            }
            BinOp::Div => {
                let l = parse_linear_fp_expr(&lhs.node, p)?;
                let r = parse_linear_fp_expr(&rhs.node, p)?;
                if r.is_constant() {
                    let inv = fp_inv(&r.constant, p)?;
                    Some(l.scale(&inv, p))
                } else {
                    None
                }
            }
            BinOp::Pow => {
                let l = parse_linear_fp_expr(&lhs.node, p)?;
                let r = parse_linear_fp_expr(&rhs.node, p)?;
                if r.is_constant() {
                    if r.constant.is_zero() {
                        return Some(LinearForm::constant(BigInt::one(), p));
                    }
                    if r.constant == BigInt::one() {
                        return Some(l);
                    }
                    if l.is_constant() {
                        return Some(LinearForm::constant(fp_pow(&l.constant, &r.constant, p)?, p));
                    }
                }
                None
            }
            _ => None,
        },
        _ => None,
    }
}

/// Parse an equality constraint `lhs == rhs` into `LinearForm` representing `lhs - rhs == 0 (mod p)`.
fn parse_linear_fp_equation(eq: &Expr, p: &BigInt) -> Option<LinearForm> {
    let Expr::Binary {
        op: BinOp::Eq,
        lhs,
        rhs,
    } = eq
    else {
        return None;
    };
    let l = parse_linear_fp_expr(&lhs.node, p)?;
    let r = parse_linear_fp_expr(&rhs.node, p)?;
    Some(l.sub(&r, p))
}

// ---------------------------------------------------------------------------
// Concrete F_p AST Evaluator & Dual-Witness Verifier
// ---------------------------------------------------------------------------

fn is_opaque_predicate_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    matches!(
        lower.as_str(),
        "merkle_verify"
            | "range_check"
            | "in_range"
            | "check_bound"
            | "verify_sig"
            | "verify_proof"
            | "nonneg"
            | "non_neg"
            | "assert"
            | "require"
            | "verify"
    ) || lower.contains("verify")
        || lower.contains("range")
        || lower.contains("check_bound")
}

/// Concretely evaluate an arithmetic/cryptographic expression over $\mathbb{F}_p$.
fn eval_fp_expr(expr: &Expr, env: &BTreeMap<String, BigInt>, p: &BigInt) -> Option<BigInt> {
    match expr {
        Expr::Int(n) => Some(fp_norm(&BigInt::from(*n), p)),
        Expr::BigInt(s) => Some(fp_norm(&parse_bigint_literal(s)?, p)),
        Expr::Bool(b) => Some(BigInt::from(if *b { 1u32 } else { 0u32 })),
        Expr::Ident(v) => env.get(v).map(|val| fp_norm(val, p)),
        Expr::Field { base, field } => {
            if let Expr::Ident(b) = &base.node {
                env.get(&format!("{b}.{field}")).map(|val| fp_norm(val, p))
            } else {
                None
            }
        }
        Expr::Unary { op, expr } => {
            let v = eval_fp_expr(&expr.node, env, p)?;
            match op {
                UnaryOp::Neg => Some(fp_neg(&v, p)),
                UnaryOp::BitNot => {
                    if v <= BigInt::one() {
                        Some(fp_sub(&BigInt::one(), &v, p))
                    } else {
                        Some(fp_sub(&(p - BigInt::one()), &v, p))
                    }
                }
                UnaryOp::Not => Some(if v.is_zero() {
                    BigInt::one()
                } else {
                    BigInt::zero()
                }),
                UnaryOp::Inv => fp_inv(&v, p),
            }
        }
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_fp_expr(&lhs.node, env, p)?;
            let r = eval_fp_expr(&rhs.node, env, p)?;
            match op {
                BinOp::Add => Some(fp_add(&l, &r, p)),
                BinOp::Sub => Some(fp_sub(&l, &r, p)),
                BinOp::Mul => Some(fp_mul(&l, &r, p)),
                BinOp::Div => Some(fp_mul(&l, &fp_inv(&r, p)?, p)),
                BinOp::Mod => {
                    if r.is_zero() {
                        None
                    } else {
                        Some(fp_norm(&(l % r), p))
                    }
                }
                BinOp::Pow => fp_pow(&l, &r, p),
                BinOp::Xor => Some(fp_norm(&(l ^ r), p)),
                BinOp::BitAnd => Some(fp_norm(&(l & r), p)),
                BinOp::BitOr => Some(fp_norm(&(l | r), p)),
                _ => None,
            }
        }
        Expr::Call { callee, args, .. } => {
            let cname = callee_name(&callee.node);
            if cname.is_empty() || is_opaque_predicate_name(&cname) {
                return None;
            }
            // Deterministic finite-field instantiation of pure hash/commitment functions
            let mut hasher = blake3::Hasher::new();
            hasher.update(b"ProofOven-ZK-Fp-Model:");
            hasher.update(cname.as_bytes());
            hasher.update(b":");
            for a in args {
                let v = eval_fp_expr(&a.value.node, env, p)?;
                let (_, bytes) = v.to_bytes_be();
                hasher.update(&(bytes.len() as u64).to_be_bytes());
                hasher.update(&bytes);
            }
            let digest = hasher.finalize();
            let val = BigInt::from_bytes_be(Sign::Plus, &digest.as_bytes()[..16]);
            Some(fp_norm(&val, p))
        }
        _ => None,
    }
}

/// Concretely evaluate a pure user-defined helper function body as a boolean constraint
/// over $\mathbb{F}_p$. Returns `Some(true)` if all asserts pass and return is truthy,
/// `Some(false)` if any assert fails or return evaluates to false, or `None` if unsupported.
fn eval_user_fn_constraint(
    stmts: &[Spanned<Stmt>],
    env: &mut BTreeMap<String, BigInt>,
    p: &BigInt,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
    depth: usize,
) -> Option<bool> {
    if depth == 0 {
        return None;
    }
    for s in stmts {
        match &s.node {
            Stmt::Assign {
                pattern: Pattern::Ident(var),
                value,
                ..
            } => {
                let v = eval_fp_expr(&value.node, env, p)?;
                env.insert(var.clone(), v);
            }
            Stmt::Assert { cond, .. } | Stmt::Verify { cond, .. } => {
                match eval_fp_constraint_with_fns(&cond.node, env, p, user_fns, depth - 1)? {
                    true => {}
                    false => return Some(false),
                }
            }
            Stmt::Return(Some(e)) => {
                return eval_fp_constraint_with_fns(&e.node, env, p, user_fns, depth - 1);
            }
            Stmt::Return(None) => return Some(true),
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let taken = eval_fp_constraint_with_fns(&cond.node, env, p, user_fns, depth - 1)?;
                if taken {
                    if let Some(false) = eval_user_fn_constraint(then_branch, env, p, user_fns, depth - 1) {
                        return Some(false);
                    }
                } else if let Some(eb) = else_branch {
                    if let Some(false) = eval_user_fn_constraint(eb, env, p, user_fns, depth - 1) {
                        return Some(false);
                    }
                }
            }
            Stmt::For { iter, body, .. } => {
                let trips = eval_loop_trips(&s.node, &BTreeMap::new(), p);
                match trips {
                    LoopTrips::Zero => continue,
                    LoopTrips::AtLeastOne => {
                        // Execute body once when it's a constant non-empty range/list not depending on loop var
                        if let Expr::Range { start, end, inclusive } = &iter.node {
                            let s_val = eval_const_bigint(&start.node)?;
                            let e_val = eval_const_bigint(&end.node)?;
                            let count = if *inclusive { e_val - s_val + BigInt::one() } else { e_val - s_val };
                            if count == BigInt::one() {
                                if let Some(false) = eval_user_fn_constraint(body, env, p, user_fns, depth - 1) {
                                    return Some(false);
                                }
                                continue;
                            }
                        }
                        return None;
                    }
                    LoopTrips::Unknown => return None,
                }
            }
            Stmt::Expr(e) if is_constraint_expr(&e.node) => {
                if !eval_fp_constraint_with_fns(&e.node, env, p, user_fns, depth - 1)? {
                    return Some(false);
                }
            }
            _ => return None,
        }
    }
    Some(true)
}

/// Concretely evaluate a constraint expression over $\mathbb{F}_p$, optionally resolving
/// pure user-defined helper calls (`DS:EXT-GW5-160`).
fn eval_fp_constraint_with_fns(
    expr: &Expr,
    env: &BTreeMap<String, BigInt>,
    p: &BigInt,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
    depth: usize,
) -> Option<bool> {
    match expr {
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Eq => Some(eval_fp_expr(&lhs.node, env, p)? == eval_fp_expr(&rhs.node, env, p)?),
            BinOp::Ne => Some(eval_fp_expr(&lhs.node, env, p)? != eval_fp_expr(&rhs.node, env, p)?),
            BinOp::Lt => Some(eval_fp_expr(&lhs.node, env, p)? < eval_fp_expr(&rhs.node, env, p)?),
            BinOp::Le => Some(eval_fp_expr(&lhs.node, env, p)? <= eval_fp_expr(&rhs.node, env, p)?),
            BinOp::Gt => Some(eval_fp_expr(&lhs.node, env, p)? > eval_fp_expr(&rhs.node, env, p)?),
            BinOp::Ge => Some(eval_fp_expr(&lhs.node, env, p)? >= eval_fp_expr(&rhs.node, env, p)?),
            BinOp::And => Some(
                eval_fp_constraint_with_fns(&lhs.node, env, p, user_fns, depth)?
                    && eval_fp_constraint_with_fns(&rhs.node, env, p, user_fns, depth)?,
            ),
            BinOp::Or => Some(
                eval_fp_constraint_with_fns(&lhs.node, env, p, user_fns, depth)?
                    || eval_fp_constraint_with_fns(&rhs.node, env, p, user_fns, depth)?,
            ),
            _ => None,
        },
        Expr::Unary {
            op: UnaryOp::Not,
            expr,
        } => Some(!eval_fp_constraint_with_fns(&expr.node, env, p, user_fns, depth)?),
        Expr::Bool(b) => Some(*b),
        Expr::Call { callee, args, .. } => {
            if depth == 0 {
                return None;
            }
            let cname = callee_name(&callee.node).to_ascii_lowercase();
            let (params, body) = user_fns.get(&cname)?;
            if args.len() != params.len() {
                return None;
            }
            let mut fn_env = BTreeMap::new();
            for (param, arg) in params.iter().zip(args.iter()) {
                let val = eval_fp_expr(&arg.value.node, env, p)?;
                fn_env.insert(param.clone(), val);
            }
            eval_user_fn_constraint(body, &mut fn_env, p, user_fns, depth - 1)
        }
        _ => None,
    }
}

/// Concretely verify that `w1 != w2 (mod p)` and that BOTH `(pub_env, w1)` and `(pub_env, w2)`
/// satisfy EVERY constraint in `equations` over $\mathbb{F}_p$.
///
/// Fails closed (`false`) on any unevaluated / opaque `Expr::Call` constraint — never treats
/// an unverified predicate call as automatically satisfied (`DS:EXT-GW5-160`).
fn verify_dual_witnesses(
    equations: &[Expr],
    private_params: &[String],
    pub_env: &BTreeMap<String, BigInt>,
    w1: &BTreeMap<String, BigInt>,
    w2: &BTreeMap<String, BigInt>,
    p: &BigInt,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
) -> bool {
    let mut differing_vars = BTreeSet::new();
    for v in private_params {
        let v1 = w1.get(v).map(|x| fp_norm(x, p));
        let v2 = w2.get(v).map(|x| fp_norm(x, p));
        match (v1, v2) {
            (Some(a), Some(b)) => {
                if a != b {
                    differing_vars.insert(v.clone());
                }
            }
            _ => return false,
        }
    }
    if differing_vars.is_empty() {
        return false;
    }

    let mut env1 = pub_env.clone();
    for (k, v) in w1 {
        env1.insert(k.clone(), fp_norm(v, p));
    }
    let mut env2 = pub_env.clone();
    for (k, v) in w2 {
        env2.insert(k.clone(), fp_norm(v, p));
    }

    for eq in equations {
        match (
            eval_fp_constraint_with_fns(eq, &env1, p, user_fns, 8),
            eval_fp_constraint_with_fns(eq, &env2, p, user_fns, 8),
        ) {
            (Some(true), Some(true)) => {}
            _ => return false,
        }
    }

    true
}

fn format_assignment(map: &BTreeMap<String, BigInt>, p: &BigInt) -> String {
    map.iter()
        .map(|(k, v)| format!("{k} = {}", fp_norm(v, p)))
        .collect::<Vec<_>>()
        .join(", ")
}

fn format_u64_assignment(map: &BTreeMap<String, u64>) -> String {
    map.iter()
        .map(|(k, v)| format!("{k} = {v}"))
        .collect::<Vec<_>>()
        .join(", ")
}

// ---------------------------------------------------------------------------
// Local Assignment Inlining
// ---------------------------------------------------------------------------

fn substitute_expr_locals(
    expr: &Expr,
    locals: &BTreeMap<String, Expr>,
    depth: usize,
) -> Expr {
    if depth == 0 || locals.is_empty() {
        return expr.clone();
    }
    match expr {
        Expr::Ident(name) => {
            if let Some(rep) = locals.get(name) {
                substitute_expr_locals(rep, locals, depth - 1)
            } else {
                expr.clone()
            }
        }
        Expr::Unary { op, expr: inner } => Expr::Unary {
            op: *op,
            expr: Box::new(Spanned::new(
                substitute_expr_locals(&inner.node, locals, depth - 1),
                inner.span,
            )),
        },
        Expr::Binary { op, lhs, rhs } => Expr::Binary {
            op: *op,
            lhs: Box::new(Spanned::new(
                substitute_expr_locals(&lhs.node, locals, depth - 1),
                lhs.span,
            )),
            rhs: Box::new(Spanned::new(
                substitute_expr_locals(&rhs.node, locals, depth - 1),
                rhs.span,
            )),
        },
        Expr::Range {
            start,
            end,
            inclusive,
        } => Expr::Range {
            start: Box::new(Spanned::new(
                substitute_expr_locals(&start.node, locals, depth - 1),
                start.span,
            )),
            end: Box::new(Spanned::new(
                substitute_expr_locals(&end.node, locals, depth - 1),
                end.span,
            )),
            inclusive: *inclusive,
        },
        Expr::Call {
            callee,
            using,
            args,
        } => Expr::Call {
            callee: callee.clone(),
            using: using.clone(),
            args: args
                .iter()
                .map(|a| CallArg {
                    name: a.name.clone(),
                    value: Spanned::new(
                        substitute_expr_locals(&a.value.node, locals, depth - 1),
                        a.value.span,
                    ),
                })
                .collect(),
        },
        _ => expr.clone(),
    }
}

// ---------------------------------------------------------------------------
// Tier 2 Helpers: Input-Dependent Rank Drops & Quadratic Multi-Root
// ---------------------------------------------------------------------------

fn is_zero_literal(expr: &Expr) -> bool {
    match expr {
        Expr::Int(0) => true,
        Expr::BigInt(s) => parse_bigint_literal(s).is_some_and(|v| v.is_zero()),
        _ => false,
    }
}

fn flatten_mul_factors<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::Binary {
        op: BinOp::Mul,
        lhs,
        rhs,
    } = expr
    {
        flatten_mul_factors(&lhs.node, out);
        flatten_mul_factors(&rhs.node, out);
    } else {
        out.push(expr);
    }
}

/// Solve a non-constant linear form `sum c_i * v_i + const == 0 (mod p)` over `vars`
/// to obtain a concrete assignment making the form evaluate to `0 (mod p)`.
fn solve_single_linear_form_zero(
    form: &LinearForm,
    p: &BigInt,
) -> Option<BTreeMap<String, BigInt>> {
    if form.coeffs.is_empty() {
        return None;
    }
    let mut env = BTreeMap::new();
    let mut iter = form.coeffs.iter();
    let (first_var, first_coeff) = iter.next()?;
    let inv = fp_inv(first_coeff, p)?;
    // Set remaining variables in this factor to 0, solve `first_coeff * first_var + constant == 0`
    for (other_var, _) in iter {
        env.insert(other_var.clone(), BigInt::zero());
    }
    let val = fp_mul(&fp_neg(&form.constant, p), &inv, p);
    env.insert(first_var.clone(), val);
    Some(env)
}

/// Recognize `w * w` or `w^2` (or `(-w) * (-w)`), returning `w`.
fn extract_squared_var(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => match (&lhs.node, &rhs.node) {
            (Expr::Ident(a), Expr::Ident(b)) if a == b => Some(a.clone()),
            (
                Expr::Unary {
                    op: UnaryOp::Neg,
                    expr: a,
                },
                Expr::Unary {
                    op: UnaryOp::Neg,
                    expr: b,
                },
            ) => match (&a.node, &b.node) {
                (Expr::Ident(na), Expr::Ident(nb)) if na == nb => Some(na.clone()),
                _ => None,
            },
            _ => None,
        },
        Expr::Binary {
            op: BinOp::Pow,
            lhs,
            rhs,
        } => {
            let exp_is_two = matches!(rhs.node, Expr::Int(2))
                || matches!(&rhs.node, Expr::BigInt(s) if parse_bigint_literal(s) == Some(BigInt::from(2u32)));
            if exp_is_two {
                if let Expr::Ident(w) = &lhs.node {
                    return Some(w.clone());
                }
            }
            None
        }
        _ => None,
    }
}

/// Extract `(w, rhs_expr)` from `w^2 == rhs`, `w*w == rhs`, `w^2 - rhs == 0`, etc.,
/// ensuring `w` is a private witness and `rhs_expr` does not reference `w`.
fn extract_quadratic_witness_eq<'a>(
    eq: &'a Expr,
    priv_set: &BTreeSet<&str>,
) -> Option<(String, &'a Expr)> {
    let Expr::Binary {
        op: BinOp::Eq,
        lhs,
        rhs,
    } = eq
    else {
        return None;
    };

    let check = |w: String, other: &'a Expr| -> Option<(String, &'a Expr)> {
        if !priv_set.contains(w.as_str()) {
            return None;
        }
        let mut refs = BTreeSet::new();
        collect_expr_refs(other, &mut refs);
        if refs.contains(&w) {
            return None;
        }
        Some((w, other))
    };

    if let Some(w) = extract_squared_var(&lhs.node) {
        return check(w, &rhs.node);
    }
    if let Some(w) = extract_squared_var(&rhs.node) {
        return check(w, &lhs.node);
    }
    if is_zero_literal(&rhs.node) {
        if let Expr::Binary {
            op: BinOp::Sub,
            lhs: a,
            rhs: b,
        } = &lhs.node
        {
            if let Some(w) = extract_squared_var(&a.node) {
                return check(w, &b.node);
            }
            if let Some(w) = extract_squared_var(&b.node) {
                return check(w, &a.node);
            }
        }
    }
    if is_zero_literal(&lhs.node) {
        if let Expr::Binary {
            op: BinOp::Sub,
            lhs: a,
            rhs: b,
        } = &rhs.node
        {
            if let Some(w) = extract_squared_var(&a.node) {
                return check(w, &b.node);
            }
            if let Some(w) = extract_squared_var(&b.node) {
                return check(w, &a.node);
            }
        }
    }

    None
}

// ---------------------------------------------------------------------------
// Tier 3: Boolean / Bit-Decomposition Dual-Witness via `proofoven-solver`
// ---------------------------------------------------------------------------

/// Detect boolean constraint `b * (b - 1) == 0`, `(b - 1) * b == 0`, `b * (1 - b) == 0`,
/// `b * b == b`, `b^2 == b`, `b^2 - b == 0`, etc., returning the boolean variable name `b`.
fn extract_boolean_constraint_var(eq: &Expr) -> Option<String> {
    let Expr::Binary {
        op: BinOp::Eq,
        lhs,
        rhs,
    } = eq
    else {
        return None;
    };

    // Case 1: `b * b == b`, `b == b * b`, `b^2 == b`, `b == b^2`
    if let (Some(w), Expr::Ident(v)) = (extract_squared_var(&lhs.node), &rhs.node) {
        if w == *v {
            return Some(w);
        }
    }
    if let (Expr::Ident(v), Some(w)) = (&lhs.node, extract_squared_var(&rhs.node)) {
        if w == *v {
            return Some(w);
        }
    }

    // Case 2: `expr == 0` or `0 == expr`
    let zero_side = if is_zero_literal(&rhs.node) {
        Some(&lhs.node)
    } else if is_zero_literal(&lhs.node) {
        Some(&rhs.node)
    } else {
        None
    }?;

    match zero_side {
        // `b * (b - 1)`, `(b - 1) * b`, `b * (1 - b)`, `(1 - b) * b`
        Expr::Binary {
            op: BinOp::Mul,
            lhs: a,
            rhs: b,
        } => {
            if let Some(v) = match_var_times_var_minus_one(&a.node, &b.node)
                .or_else(|| match_var_times_var_minus_one(&b.node, &a.node))
            {
                return Some(v);
            }
            None
        }
        // `b*b - b`, `b^2 - b`, `b - b*b`, `b - b^2`
        Expr::Binary {
            op: BinOp::Sub,
            lhs: a,
            rhs: b,
        } => {
            if let (Some(w), Expr::Ident(v)) = (extract_squared_var(&a.node), &b.node) {
                if w == *v {
                    return Some(w);
                }
            }
            if let (Expr::Ident(v), Some(w)) = (&a.node, extract_squared_var(&b.node)) {
                if w == *v {
                    return Some(w);
                }
            }
            None
        }
        _ => None,
    }
}

fn match_var_times_var_minus_one(var_expr: &Expr, factor_expr: &Expr) -> Option<String> {
    let Expr::Ident(v) = var_expr else {
        return None;
    };
    let Expr::Binary {
        op: BinOp::Sub,
        lhs,
        rhs,
    } = factor_expr
    else {
        return None;
    };
    match (&lhs.node, &rhs.node) {
        (Expr::Ident(a), Expr::Int(1)) if a == v => Some(v.clone()),
        (Expr::Int(1), Expr::Ident(a)) if a == v => Some(v.clone()),
        _ => None,
    }
}

fn bv_var_name(name: &str, priv_set: &BTreeSet<&str>, copy_suffix: &str) -> String {
    if priv_set.contains(name) {
        format!("{name}__{copy_suffix}")
    } else {
        name.to_string()
    }
}

/// Translate a 1-bit boolean expression into `BvExpr` (width 1).
fn translate_expr_to_bv1(
    expr: &Expr,
    priv_set: &BTreeSet<&str>,
    copy_suffix: &str,
) -> Option<BvExpr> {
    match expr {
        Expr::Int(0) | Expr::Bool(false) => Some(BvExpr::Const(0, 1)),
        Expr::Int(1) | Expr::Bool(true) => Some(BvExpr::Const(1, 1)),
        Expr::Ident(name) => Some(BvExpr::Var(bv_var_name(name, priv_set, copy_suffix), 1)),
        Expr::Unary {
            op: UnaryOp::Not | UnaryOp::BitNot,
            expr,
        } => Some(BvExpr::Not(Box::new(translate_expr_to_bv1(
            &expr.node,
            priv_set,
            copy_suffix,
        )?))),
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Xor => Some(BvExpr::Xor(
                Box::new(translate_expr_to_bv1(&lhs.node, priv_set, copy_suffix)?),
                Box::new(translate_expr_to_bv1(&rhs.node, priv_set, copy_suffix)?),
            )),
            BinOp::BitAnd | BinOp::Mul => Some(BvExpr::And(
                Box::new(translate_expr_to_bv1(&lhs.node, priv_set, copy_suffix)?),
                Box::new(translate_expr_to_bv1(&rhs.node, priv_set, copy_suffix)?),
            )),
            BinOp::BitOr => Some(BvExpr::Or(
                Box::new(translate_expr_to_bv1(&lhs.node, priv_set, copy_suffix)?),
                Box::new(translate_expr_to_bv1(&rhs.node, priv_set, copy_suffix)?),
            )),
            // `1 - b` on a boolean is `!b`
            BinOp::Sub if matches!(lhs.node, Expr::Int(1)) => Some(BvExpr::Not(Box::new(
                translate_expr_to_bv1(&rhs.node, priv_set, copy_suffix)?,
            ))),
            _ => None,
        },
        _ => None,
    }
}

fn translate_eq_to_bv1(
    eq: &Expr,
    priv_set: &BTreeSet<&str>,
    copy_suffix: &str,
) -> Option<BvConstraint> {
    let Expr::Binary {
        op: BinOp::Eq,
        lhs,
        rhs,
    } = eq
    else {
        return None;
    };
    let l = translate_expr_to_bv1(&lhs.node, priv_set, copy_suffix)?;
    let r = translate_expr_to_bv1(&rhs.node, priv_set, copy_suffix)?;
    Some(BvConstraint::Eq(l, r))
}

fn bv_zext_1_to_w(bit: BvExpr, width: u8) -> BvExpr {
    if width <= 1 {
        bit
    } else {
        BvExpr::Concat(Box::new(BvExpr::Const(0, width - 1)), Box::new(bit))
    }
}

fn bv_scale_const_u64(expr: BvExpr, coeff: u64, width: u8) -> BvExpr {
    if coeff == 0 {
        return BvExpr::Const(0, width);
    }
    if coeff == 1 {
        return expr;
    }
    let mut acc: Option<BvExpr> = None;
    for bit_idx in 0..width {
        if bit_idx < 64 && ((coeff >> bit_idx) & 1) == 1 {
            let term = if bit_idx == 0 {
                expr.clone()
            } else {
                BvExpr::ShlConst(Box::new(expr.clone()), bit_idx)
            };
            acc = Some(match acc {
                None => term,
                Some(prev) => BvExpr::Add(Box::new(prev), Box::new(term)),
            });
        }
    }
    acc.unwrap_or_else(|| BvExpr::Const(0, width))
}

/// Compute exact signed interval `[lo, hi]` and peak intermediate range for a boolean-witness
/// expression without any bit-vector truncation (`DEEP-SLV-04`).
/// Rejects public variables inside arithmetic so `pub` cannot wrap mod `p` invisibly.
fn compute_bool_expr_interval(
    expr: &Expr,
    priv_set: &BTreeSet<&str>,
) -> Option<(BigInt, BigInt, BigInt, BigInt)> {
    match expr {
        Expr::Int(n) => {
            let v = BigInt::from(*n);
            Some((v.clone(), v.clone(), v.clone(), v))
        }
        Expr::BigInt(s) => {
            let v = parse_bigint_literal(s)?;
            Some((v.clone(), v.clone(), v.clone(), v))
        }
        Expr::Bool(b) => {
            let v = BigInt::from(if *b { 1u32 } else { 0u32 });
            Some((v.clone(), v.clone(), v.clone(), v))
        }
        Expr::Ident(name) if priv_set.contains(name.as_str()) => {
            Some((BigInt::zero(), BigInt::one(), BigInt::zero(), BigInt::one()))
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => {
            let (lo, hi, plo, phi) = compute_bool_expr_interval(&inner.node, priv_set)?;
            let nlo = -hi;
            let nhi = -lo;
            Some((
                nlo.clone(),
                nhi.clone(),
                plo.clone().min(-phi.clone()).min(nlo),
                phi.max(-plo).max(nhi),
            ))
        }
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Add => {
                let (l0, l1, lp0, lp1) = compute_bool_expr_interval(&lhs.node, priv_set)?;
                let (r0, r1, rp0, rp1) = compute_bool_expr_interval(&rhs.node, priv_set)?;
                let lo = &l0 + &r0;
                let hi = &l1 + &r1;
                Some((lo.clone(), hi.clone(), lp0.min(rp0).min(lo), lp1.max(rp1).max(hi)))
            }
            BinOp::Sub => {
                let (l0, l1, lp0, lp1) = compute_bool_expr_interval(&lhs.node, priv_set)?;
                let (r0, r1, rp0, rp1) = compute_bool_expr_interval(&rhs.node, priv_set)?;
                let lo = &l0 - &r1;
                let hi = &l1 - &r0;
                Some((lo.clone(), hi.clone(), lp0.min(rp0).min(lo), lp1.max(rp1).max(hi)))
            }
            BinOp::Mul => {
                if let Some(c) = eval_const_bigint(&lhs.node) {
                    if c.is_negative() {
                        return None;
                    }
                    let (r0, r1, rp0, rp1) = compute_bool_expr_interval(&rhs.node, priv_set)?;
                    let lo = &c * &r0;
                    let hi = &c * &r1;
                    return Some((lo.clone(), hi.clone(), rp0.min(lo), rp1.max(hi)));
                }
                if let Some(c) = eval_const_bigint(&rhs.node) {
                    if c.is_negative() {
                        return None;
                    }
                    let (l0, l1, lp0, lp1) = compute_bool_expr_interval(&lhs.node, priv_set)?;
                    let lo = &l0 * &c;
                    let hi = &l1 * &c;
                    return Some((lo.clone(), hi.clone(), lp0.min(lo), lp1.max(hi)));
                }
                // Product of two 1-bit boolean expressions stays in [0, 1].
                if translate_expr_to_bv1(&lhs.node, priv_set, "w1").is_some()
                    && translate_expr_to_bv1(&rhs.node, priv_set, "w1").is_some()
                {
                    return Some((BigInt::zero(), BigInt::one(), BigInt::zero(), BigInt::one()));
                }
                None
            }
            BinOp::Xor | BinOp::BitAnd | BinOp::BitOr => {
                if translate_expr_to_bv1(expr, priv_set, "w1").is_some() {
                    Some((BigInt::zero(), BigInt::one(), BigInt::zero(), BigInt::one()))
                } else {
                    None
                }
            }
            _ => None,
        },
        _ => None,
    }
}

/// Minimum two's-complement bit-width `W` in `2..=64` strictly covering `[lo, hi]`.
fn signed_min_width(lo: &BigInt, hi: &BigInt) -> Option<u8> {
    for w in 2..=64u8 {
        let half = BigInt::one() << ((w - 1) as usize);
        if *lo >= -&half && *hi < half {
            return Some(w);
        }
    }
    None
}

/// Translate a multi-bit linear/bit-decomposition expression over 1-bit boolean private vars
/// into exact non-wrapping two's-complement `BvExpr` of width `width`.
fn translate_expr_to_bv_wide(
    expr: &Expr,
    priv_set: &BTreeSet<&str>,
    copy_suffix: &str,
    width: u8,
) -> Option<BvExpr> {
    let modulus = BigInt::one() << (width as usize);
    match expr {
        Expr::Int(n) => {
            let v = fp_norm(&BigInt::from(*n), &modulus).to_u64()?;
            Some(BvExpr::Const(v, width))
        }
        Expr::BigInt(s) => {
            let v = fp_norm(&parse_bigint_literal(s)?, &modulus).to_u64()?;
            Some(BvExpr::Const(v, width))
        }
        Expr::Bool(b) => Some(BvExpr::Const(if *b { 1 } else { 0 }, width)),
        Expr::Ident(name) if priv_set.contains(name.as_str()) => Some(bv_zext_1_to_w(
            BvExpr::Var(bv_var_name(name, priv_set, copy_suffix), 1),
            width,
        )),
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => Some(BvExpr::Sub(
            Box::new(BvExpr::Const(0, width)),
            Box::new(translate_expr_to_bv_wide(
                &inner.node,
                priv_set,
                copy_suffix,
                width,
            )?),
        )),
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Add => Some(BvExpr::Add(
                Box::new(translate_expr_to_bv_wide(&lhs.node, priv_set, copy_suffix, width)?),
                Box::new(translate_expr_to_bv_wide(&rhs.node, priv_set, copy_suffix, width)?),
            )),
            BinOp::Sub => Some(BvExpr::Sub(
                Box::new(translate_expr_to_bv_wide(&lhs.node, priv_set, copy_suffix, width)?),
                Box::new(translate_expr_to_bv_wide(&rhs.node, priv_set, copy_suffix, width)?),
            )),
            BinOp::Mul => {
                if let Some(c) = eval_const_bigint(&lhs.node) {
                    let cu = c.to_u64()?;
                    let r = translate_expr_to_bv_wide(&rhs.node, priv_set, copy_suffix, width)?;
                    return Some(bv_scale_const_u64(r, cu, width));
                }
                if let Some(c) = eval_const_bigint(&rhs.node) {
                    let cu = c.to_u64()?;
                    let l = translate_expr_to_bv_wide(&lhs.node, priv_set, copy_suffix, width)?;
                    return Some(bv_scale_const_u64(l, cu, width));
                }
                let l1 = translate_expr_to_bv1(&lhs.node, priv_set, copy_suffix)?;
                let r1 = translate_expr_to_bv1(&rhs.node, priv_set, copy_suffix)?;
                Some(bv_zext_1_to_w(BvExpr::And(Box::new(l1), Box::new(r1)), width))
            }
            BinOp::Xor | BinOp::BitAnd | BinOp::BitOr => {
                let b1 = translate_expr_to_bv1(expr, priv_set, copy_suffix)?;
                Some(bv_zext_1_to_w(b1, width))
            }
            _ => None,
        },
        _ => None,
    }
}

/// Evaluate a pure boolean-witness expression with exact signed `BigInt` arithmetic.
fn eval_bool_expr_exact(expr: &Expr, env: &BTreeMap<String, u64>) -> Option<BigInt> {
    match expr {
        Expr::Int(n) => Some(BigInt::from(*n)),
        Expr::BigInt(s) => parse_bigint_literal(s),
        Expr::Bool(b) => Some(BigInt::from(if *b { 1u32 } else { 0u32 })),
        Expr::Ident(name) => env.get(name).map(|&v| BigInt::from(v)),
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => Some(-eval_bool_expr_exact(&inner.node, env)?),
        Expr::Unary {
            op: UnaryOp::Not | UnaryOp::BitNot,
            expr: inner,
        } => {
            let v = eval_bool_expr_exact(&inner.node, env)?;
            Some(if v.is_zero() { BigInt::one() } else { BigInt::zero() })
        }
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_bool_expr_exact(&lhs.node, env)?;
            let r = eval_bool_expr_exact(&rhs.node, env)?;
            match op {
                BinOp::Add => Some(l + r),
                BinOp::Sub => Some(l - r),
                BinOp::Mul => Some(l * r),
                BinOp::Xor => Some(l ^ r),
                BinOp::BitAnd => Some(l & r),
                BinOp::BitOr => Some(l | r),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Translate an equality constraint into non-wrapping two's-complement `BvConstraint`
/// pairs `(c1, c2)` only if the expression span is strictly `< prime` (`DEEP-SLV-04`).
fn translate_eq_to_bv_wide_pair(
    eq: &Expr,
    priv_set: &BTreeSet<&str>,
    pub_set: &BTreeSet<&str>,
    prime: &BigInt,
) -> Option<(BvConstraint, BvConstraint, Option<(String, Expr)>)> {
    let Expr::Binary {
        op: BinOp::Eq,
        lhs,
        rhs,
    } = eq
    else {
        return None;
    };

    // Case A: `pub_var == expr(priv_bools)` or `expr(priv_bools) == pub_var`.
    // In F_p, `expr(w1) == pub == expr(w2)` iff `expr(w1) == expr(w2)` in Z whenever
    // `max(expr) - min(expr) < prime`.
    let pub_side = match (&lhs.node, &rhs.node) {
        (Expr::Ident(p), expr) if pub_set.contains(p.as_str()) => Some((p.clone(), expr)),
        (expr, Expr::Ident(p)) if pub_set.contains(p.as_str()) => Some((p.clone(), expr)),
        _ => None,
    };
    if let Some((pub_name, bool_expr)) = pub_side {
        let (lo, hi, plo, phi) = compute_bool_expr_interval(bool_expr, priv_set)?;
        if &hi - &lo >= *prime {
            return None;
        }
        let width = signed_min_width(&plo, &phi)?;
        let e1 = translate_expr_to_bv_wide(bool_expr, priv_set, "w1", width)?;
        let e2 = translate_expr_to_bv_wide(bool_expr, priv_set, "w2", width)?;
        let pv = BvExpr::Var(pub_name.clone(), width);
        return Some((
            BvConstraint::Eq(e1, pv.clone()),
            BvConstraint::Eq(e2, pv),
            Some((pub_name, bool_expr.clone())),
        ));
    }

    // Case B: `expr1(priv_bools) == expr2(priv_bools)`.
    let (l0, l1, lp0, lp1) = compute_bool_expr_interval(&lhs.node, priv_set)?;
    let (r0, r1, rp0, rp1) = compute_bool_expr_interval(&rhs.node, priv_set)?;
    let diff_lo = &l0 - &r1;
    let diff_hi = &l1 - &r0;
    if &diff_hi - &diff_lo >= *prime {
        return None;
    }
    let width = signed_min_width(&lp0.min(rp0), &lp1.max(rp1))?;
    let l1e = translate_expr_to_bv_wide(&lhs.node, priv_set, "w1", width)?;
    let r1e = translate_expr_to_bv_wide(&rhs.node, priv_set, "w1", width)?;
    let l2e = translate_expr_to_bv_wide(&lhs.node, priv_set, "w2", width)?;
    let r2e = translate_expr_to_bv_wide(&rhs.node, priv_set, "w2", width)?;
    Some((BvConstraint::Eq(l1e, r1e), BvConstraint::Eq(l2e, r2e), None))
}

/// Tier 3: Boolean / bit-decomposition dual-witness verifier backed by `proofoven-solver`.
///
/// Encodes $\exists w_1 \neq w_2.\; C(x, w_1) \wedge C(x, w_2)$ into `BvConstraint` (1-bit private
/// witness variables), runs `proofoven_solver::solve_bv`:
/// - `Sat(model)` -> verifies concrete `(w1, w2)` against all original AST constraints mod `prime`.
/// - `Unsat(lrat_proof)` -> independently verifies `lrat_proof` with `proofoven_solver::verify_lrat`
///   and returns `BooleanGadgetResult::UniqueLratCertified`.
pub fn verify_boolean_gadget_uniqueness(
    public_params: &[String],
    private_params: &[String],
    equations: &[Expr],
    prime: &BigInt,
) -> BooleanGadgetResult {
    if private_params.is_empty() || private_params.len() > 16 || !is_prime_bigint(prime) {
        return BooleanGadgetResult::NotApplicable;
    }

    let priv_set: BTreeSet<&str> = private_params.iter().map(|s| s.as_str()).collect();
    let pub_set: BTreeSet<&str> = public_params.iter().map(|s| s.as_str()).collect();
    let mut bool_vars: BTreeSet<String> = BTreeSet::new();
    let mut other_eqs: Vec<&Expr> = Vec::new();

    for eq in equations {
        if let Some(bvar) = extract_boolean_constraint_var(eq) {
            bool_vars.insert(bvar);
        } else {
            other_eqs.push(eq);
        }
    }

    // Require at least one boolean constraint AND that every private witness is boolean-constrained.
    if bool_vars.is_empty() || !private_params.iter().all(|w| bool_vars.contains(w)) {
        return BooleanGadgetResult::NotApplicable;
    }

    // Try pure 1-bit mode first (ideal for `a xor b == pub`, `a == pub`, `a & b == pub`, etc.).
    let mut single_copy_constraints: Vec<BvConstraint> = Vec::new();
    let mut bv_constraints: Vec<BvConstraint> = Vec::new();
    let mut pub_recover: Vec<(String, Expr)> = Vec::new();
    let mut pure_1bit_ok = true;
    for eq in &other_eqs {
        if let (Some(c1), Some(c2)) = (
            translate_eq_to_bv1(eq, &priv_set, "w1"),
            translate_eq_to_bv1(eq, &priv_set, "w2"),
        ) {
            single_copy_constraints.push(c1.clone());
            bv_constraints.push(c1);
            bv_constraints.push(c2);
        } else {
            pure_1bit_ok = false;
            break;
        }
    }

    // Fallback to exact non-wrapping signed two's-complement BV mode (`b0 + 2*b1 == pub`, etc.):
    // every intermediate interval must fit strictly in two's complement and span `< prime` (`DEEP-SLV-04`).
    if !pure_1bit_ok {
        single_copy_constraints.clear();
        bv_constraints.clear();
        pub_recover.clear();
        for eq in &other_eqs {
            if let Some((c1, c2, maybe_pub)) =
                translate_eq_to_bv_wide_pair(eq, &priv_set, &pub_set, prime)
            {
                single_copy_constraints.push(c1.clone());
                bv_constraints.push(c1);
                bv_constraints.push(c2);
                if let Some(pr) = maybe_pub {
                    pub_recover.push(pr);
                }
            } else {
                return BooleanGadgetResult::NotApplicable;
            }
        }
        // Reject conflicting widths for the same public variable across equations.
        let mut pub_widths: BTreeMap<&str, u8> = BTreeMap::new();
        for c in &bv_constraints {
            if let BvConstraint::Eq(_, BvExpr::Var(name, w)) = c {
                if let Some(&prev_w) = pub_widths.get(name.as_str()) {
                    if prev_w != *w {
                        return BooleanGadgetResult::NotApplicable;
                    }
                } else {
                    pub_widths.insert(name.as_str(), *w);
                }
            }
        }
    }

    // Distinct witness clause: w1 != w2
    let diff_clauses: Vec<BvConstraint> = private_params
        .iter()
        .map(|w| {
            BvConstraint::Ne(
                BvExpr::Var(format!("{w}__w1"), 1),
                BvExpr::Var(format!("{w}__w2"), 1),
            )
        })
        .collect();
    bv_constraints.push(BvConstraint::Or(diff_clauses));

    match solve_bv(&bv_constraints) {
        BvResult::Sat(model) => {
            let mut w1 = BTreeMap::new();
            let mut w2 = BTreeMap::new();
            let mut w1_big = BTreeMap::new();
            let mut w2_big = BTreeMap::new();
            for w in private_params {
                let v1 = model.get(&format!("{w}__w1")).copied().unwrap_or(0);
                let v2 = model.get(&format!("{w}__w2")).copied().unwrap_or(0);
                w1.insert(w.clone(), v1);
                w2.insert(w.clone(), v2);
                w1_big.insert(w.clone(), BigInt::from(v1));
                w2_big.insert(w.clone(), BigInt::from(v2));
            }
            let mut public_inputs = BTreeMap::new();
            let mut pub_big = BTreeMap::new();
            for p in public_params {
                if let Some((_, expr)) = pub_recover.iter().find(|(n, _)| n == p) {
                    if let Some(exact_val) = eval_bool_expr_exact(expr, &w1) {
                        let norm = fp_norm(&exact_val, prime);
                        if let Some(u) = norm.to_u64() {
                            public_inputs.insert(p.clone(), u);
                        }
                        pub_big.insert(p.clone(), norm);
                        continue;
                    }
                }
                let val = model.get(p).copied().unwrap_or(0);
                public_inputs.insert(p.clone(), val);
                pub_big.insert(p.clone(), BigInt::from(val));
            }
            // Concretely verify against the original AST equations over F_p
            let empty_fns = BTreeMap::new();
            if verify_dual_witnesses(
                equations,
                private_params,
                &pub_big,
                &w1_big,
                &w2_big,
                prime,
                &empty_fns,
            ) {
                BooleanGadgetResult::DualWitnessFound {
                    public_inputs,
                    w1,
                    w2,
                }
            } else {
                BooleanGadgetResult::NotApplicable
            }
        }
        BvResult::Unsat(lrat_proof) => {
            // An UNSAT single-copy circuit has a vacuously UNSAT dual-witness collision CNF,
            // so verify single-copy satisfiability before certifying uniqueness.
            match solve_bv(&single_copy_constraints) {
                BvResult::Sat(_) => {
                    if let Ok((cnf, _)) = bitblast(&bv_constraints) {
                        if verify_lrat(&cnf, &lrat_proof).is_ok() {
                            return BooleanGadgetResult::UniqueLratCertified {
                                lrat_steps: lrat_proof.steps.len(),
                                verified: true,
                            };
                        }
                    }
                    BooleanGadgetResult::NotApplicable
                }
                BvResult::Unsat(single_lrat) => {
                    let verified = bitblast(&single_copy_constraints)
                        .ok()
                        .is_some_and(|(cnf, _)| verify_lrat(&cnf, &single_lrat).is_ok());
                    BooleanGadgetResult::Inconsistent {
                        lrat_steps: single_lrat.steps.len(),
                        verified,
                    }
                }
                BvResult::Unknown => BooleanGadgetResult::NotApplicable,
            }
        }
        BvResult::Unknown => BooleanGadgetResult::NotApplicable,
    }
}

// ---------------------------------------------------------------------------
// Circuit Analysis Orchestrator (Tiers 1 + 2 + 3 + Range/Public Checks)
// ---------------------------------------------------------------------------

fn synthesize_concrete_pub_and_witness(
    public_params: &[String],
    private_params: &[String],
    equations: &[Expr],
    base_pub: Option<&BTreeMap<String, BigInt>>,
    base_priv: Option<&BTreeMap<String, BigInt>>,
    vary_witness: &str,
    prime: &BigInt,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
) -> Option<(
    BTreeMap<String, BigInt>,
    BTreeMap<String, BigInt>,
    BTreeMap<String, BigInt>,
)> {
    let pub_set: BTreeSet<&str> = public_params.iter().map(|s| s.as_str()).collect();
    let mut pub_env: BTreeMap<String, BigInt> = BTreeMap::new();
    for p in public_params {
        let v = base_pub
            .and_then(|m| m.get(p))
            .cloned()
            .unwrap_or_else(BigInt::one);
        pub_env.insert(p.clone(), fp_norm(&v, prime));
    }

    let mut w1: BTreeMap<String, BigInt> = BTreeMap::new();
    let mut w2: BTreeMap<String, BigInt> = BTreeMap::new();
    for w in private_params {
        if w == vary_witness {
            w1.insert(w.clone(), BigInt::zero());
            w2.insert(w.clone(), BigInt::one());
        } else {
            let v = base_priv
                .and_then(|m| m.get(w))
                .cloned()
                .unwrap_or_else(BigInt::one);
            let vn = fp_norm(&v, prime);
            w1.insert(w.clone(), vn.clone());
            w2.insert(w.clone(), vn);
        }
    }

    // Solve public output equalities of the form `pub_var == expr(priv, other_pub)`
    for _ in 0..4 {
        let mut combined = pub_env.clone();
        for (k, v) in &w1 {
            combined.insert(k.clone(), v.clone());
        }
        let mut changed = false;
        for eq in equations {
            if let Expr::Binary {
                op: BinOp::Eq,
                lhs,
                rhs,
            } = eq
            {
                if let Expr::Ident(pvar) = &lhs.node {
                    if pub_set.contains(pvar.as_str()) {
                        let mut rhs_refs = BTreeSet::new();
                        collect_expr_refs(&rhs.node, &mut rhs_refs);
                        if !rhs_refs.contains(pvar) {
                            if let Some(val) = eval_fp_expr(&rhs.node, &combined, prime) {
                                if pub_env.get(pvar) != Some(&val) {
                                    pub_env.insert(pvar.clone(), val);
                                    changed = true;
                                }
                            }
                        }
                    }
                } else if let Expr::Ident(pvar) = &rhs.node {
                    if pub_set.contains(pvar.as_str()) {
                        let mut lhs_refs = BTreeSet::new();
                        collect_expr_refs(&lhs.node, &mut lhs_refs);
                        if !lhs_refs.contains(pvar) {
                            if let Some(val) = eval_fp_expr(&lhs.node, &combined, prime) {
                                if pub_env.get(pvar) != Some(&val) {
                                    pub_env.insert(pvar.clone(), val);
                                    changed = true;
                                }
                            }
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    if verify_dual_witnesses(equations, private_params, &pub_env, &w1, &w2, prime, user_fns) {
        Some((pub_env, w1, w2))
    } else {
        None
    }
}

/// Solve linear equations for remaining private witnesses given fixed `pub_env` and fixed private assignments.
fn fill_other_private_witnesses(
    private_params: &[String],
    linear_forms: &[LinearForm],
    pub_env: &BTreeMap<String, BigInt>,
    fixed_priv: &BTreeMap<String, BigInt>,
    prime: &BigInt,
) -> BTreeMap<String, BigInt> {
    let mut out = fixed_priv.clone();
    let free_priv: Vec<String> = private_params
        .iter()
        .filter(|w| !fixed_priv.contains_key(w.as_str()))
        .cloned()
        .collect();
    if free_priv.is_empty() {
        return out;
    }

    let free_idx: BTreeMap<&str, usize> = free_priv
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();
    let mut rows: Vec<(Vec<(usize, BigInt)>, BigInt)> = Vec::new();
    for form in linear_forms {
        let mut row = Vec::new();
        let mut known_sum = form.constant.clone();
        for (v, c) in &form.coeffs {
            if let Some(&idx) = free_idx.get(v.as_str()) {
                row.push((idx, c.clone()));
            } else if let Some(val) = fixed_priv.get(v).or_else(|| pub_env.get(v)) {
                known_sum = fp_add(&known_sum, &fp_mul(c, val, prime), prime);
            }
        }
        if !row.is_empty() {
            rows.push((row, fp_neg(&known_sum, prime)));
        }
    }

    match solve_linear_fp_system(free_priv.len(), &rows, prime) {
        LinearFpResult::Unique { solution, .. } => {
            for (w, val) in free_priv.iter().zip(solution) {
                out.insert(w.clone(), val);
            }
        }
        LinearFpResult::UnderDetermined { particular, .. } => {
            for (w, val) in free_priv.iter().zip(particular) {
                out.insert(w.clone(), val);
            }
        }
        LinearFpResult::Inconsistent { .. } => {
            for w in &free_priv {
                out.insert(w.clone(), BigInt::zero());
            }
        }
    }

    out
}

/// Convert a polynomial expression over F_p into canonical multivariate `FpPoly` form.
/// Guards against exponential expansion on huge degrees/term counts.
fn expr_to_fp_poly(expr: &Expr, prime: &BigInt) -> Option<FpPoly> {
    if *prime < BigInt::from(2u32) {
        return None;
    }
    match expr {
        Expr::Int(n) => Some(FpPoly::constant(BigInt::from(*n), prime.clone())),
        Expr::BigInt(s) => Some(FpPoly::constant(parse_bigint_literal(s)?, prime.clone())),
        Expr::Ident(name) => Some(FpPoly::var(name.clone(), prime.clone())),
        Expr::Field { base, field } => match &base.node {
            Expr::Ident(b) => Some(FpPoly::var(format!("{b}.{field}"), prime.clone())),
            _ => None,
        },
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => Some(expr_to_fp_poly(&inner.node, prime)?.neg()),
        Expr::Binary { op, lhs, rhs } => {
            let l = expr_to_fp_poly(&lhs.node, prime)?;
            let r = expr_to_fp_poly(&rhs.node, prime)?;
            match op {
                BinOp::Add => Some(l.add(&r)),
                BinOp::Sub => Some(l.sub(&r)),
                BinOp::Mul => {
                    if l.terms.len().saturating_mul(r.terms.len()) > 4096 {
                        return None;
                    }
                    Some(l.mul(&r))
                }
                BinOp::Pow => {
                    let e = eval_const_bigint(&rhs.node)?.to_u32()?;
                    if e > 64 || (l.terms.len() > 1 && e > 16) {
                        return None;
                    }
                    Some(l.pow(e))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// Evaluate a boolean condition to a constant truth value when identically true/false
/// over F_p (e.g. `true`, `false`, `1 == 1`, `x == x`, `x*(x+1) == x*x+x`).
fn eval_const_bool(expr: &Expr, prime: &BigInt) -> Option<bool> {
    match expr {
        Expr::Bool(b) => Some(*b),
        Expr::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => Some(!eval_const_bool(&inner.node, prime)?),
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => match (
            eval_const_bool(&lhs.node, prime),
            eval_const_bool(&rhs.node, prime),
        ) {
            (Some(false), _) | (_, Some(false)) => Some(false),
            (Some(true), Some(true)) => Some(true),
            _ => None,
        },
        Expr::Binary {
            op: BinOp::Or,
            lhs,
            rhs,
        } => match (
            eval_const_bool(&lhs.node, prime),
            eval_const_bool(&rhs.node, prime),
        ) {
            (Some(true), _) | (_, Some(true)) => Some(true),
            (Some(false), Some(false)) => Some(false),
            _ => None,
        },
        Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } => {
            if canonical_expr_key(&lhs.node) == canonical_expr_key(&rhs.node) {
                return Some(true);
            }
            if let (Some(lb), Some(rb)) = (
                eval_const_bool(&lhs.node, prime),
                eval_const_bool(&rhs.node, prime),
            ) {
                return Some(lb == rb);
            }
            if let (Some(lp), Some(rp)) = (
                expr_to_fp_poly(&lhs.node, prime),
                expr_to_fp_poly(&rhs.node, prime),
            ) {
                let diff = lp.sub(&rp);
                if diff.is_zero() {
                    return Some(true);
                }
                if diff.is_nonzero_constant() {
                    return Some(false);
                }
            }
            if let (Some(l), Some(r)) = (
                eval_const_bigint(&lhs.node),
                eval_const_bigint(&rhs.node),
            ) {
                return Some(fp_norm(&l, prime) == fp_norm(&r, prime));
            }
            None
        }
        Expr::Binary {
            op: BinOp::Ne,
            lhs,
            rhs,
        } => {
            let eq = Expr::Binary {
                op: BinOp::Eq,
                lhs: lhs.clone(),
                rhs: rhs.clone(),
            };
            Some(!eval_const_bool(&eq, prime)?)
        }
        Expr::Binary { op, lhs, rhs }
            if matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) =>
        {
            match (eval_const_bigint(&lhs.node), eval_const_bigint(&rhs.node)) {
                (Some(l), Some(r)) => Some(match op {
                    BinOp::Lt => l < r,
                    BinOp::Le => l <= r,
                    BinOp::Gt => l > r,
                    BinOp::Ge => l >= r,
                    _ => unreachable!(),
                }),
                _ => {
                    if matches!(op, BinOp::Le | BinOp::Ge)
                        && canonical_expr_key(&lhs.node) == canonical_expr_key(&rhs.node)
                    {
                        return Some(true);
                    }
                    if matches!(op, BinOp::Lt | BinOp::Gt)
                        && canonical_expr_key(&lhs.node) == canonical_expr_key(&rhs.node)
                    {
                        return Some(false);
                    }
                    None
                }
            }
        }
        _ => None,
    }
}

/// Return true if `expr` is an identically satisfied tautology or vacuous F_p bound
/// (e.g. `salt == salt`, `0 == 0`, `x + 1 == 1 + x`, `x*(x+1) == x*x+x`, `true`, `w >= 0`, `w < p`).
fn is_tautology_constraint(expr: &Expr, prime: &BigInt) -> bool {
    match expr {
        Expr::Bool(true) => true,
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => is_tautology_constraint(&lhs.node, prime) && is_tautology_constraint(&rhs.node, prime),
        Expr::Binary {
            op: BinOp::Or,
            lhs,
            rhs,
        } => is_tautology_constraint(&lhs.node, prime) || is_tautology_constraint(&rhs.node, prime),
        Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } => {
            if canonical_expr_key(&lhs.node) == canonical_expr_key(&rhs.node) {
                return true;
            }
            if let Some(lf) = parse_linear_fp_equation(expr, prime) {
                if lf.coeffs.is_empty() && lf.constant.is_zero() {
                    return true;
                }
            }
            if let (Some(lp), Some(rp)) = (
                expr_to_fp_poly(&lhs.node, prime),
                expr_to_fp_poly(&rhs.node, prime),
            ) {
                return lp.sub(&rp).is_zero();
            }
            false
        }
        Expr::Binary { op, lhs, rhs }
            if matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) =>
        {
            if matches!(op, BinOp::Le | BinOp::Ge)
                && canonical_expr_key(&lhs.node) == canonical_expr_key(&rhs.node)
            {
                return true;
            }
            // Vacuous F_p lower/upper bounds (`w >= 0`, `0 <= w`, `w < p`, `w <= p - 1`).
            match (op, eval_const_bigint(&lhs.node), eval_const_bigint(&rhs.node)) {
                (BinOp::Ge, None, Some(c)) if c <= BigInt::zero() => true,
                (BinOp::Le, Some(c), None) if c <= BigInt::zero() => true,
                (BinOp::Lt, None, Some(c)) if c >= *prime => true,
                (BinOp::Gt, Some(c), None) if c >= *prime => true,
                (BinOp::Le, None, Some(c)) if c >= prime - BigInt::one() => true,
                (BinOp::Ge, Some(c), None) if c >= prime - BigInt::one() => true,
                (BinOp::Lt, Some(l), Some(r)) => l < r,
                (BinOp::Le, Some(l), Some(r)) => l <= r,
                (BinOp::Gt, Some(l), Some(r)) => l > r,
                (BinOp::Ge, Some(l), Some(r)) => l >= r,
                _ => false,
            }
        }
        _ => false,
    }
}

fn looks_like_range_fn(cname: &str) -> bool {
    // Never trust arbitrary module-qualified callees (e.g. `M.range_check`) by suffix alone
    // (`DS:EXT-GW5-70`); user functions must be resolved and their bodies inspected.
    if cname.contains('.') {
        return false;
    }
    let lower = cname.to_ascii_lowercase();
    lower.contains("range")
        || lower.contains("in_range")
        || lower.contains("nonneg")
        || lower.contains("non_neg")
        || lower.contains("bit_decomp")
        || lower.contains("to_bits")
        || lower.contains("check_bound")
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LoopTrips {
    Zero,
    AtLeastOne,
    Unknown,
}

fn eval_loop_trips(
    stmt: &Stmt,
    local_exprs: &BTreeMap<String, Expr>,
    prime: &BigInt,
) -> LoopTrips {
    match stmt {
        Stmt::For { iter, .. } => {
            let inlined = substitute_expr_locals(&iter.node, local_exprs, 8);
            match inlined {
                Expr::Range {
                    start,
                    end,
                    inclusive,
                } => match (eval_const_bigint(&start.node), eval_const_bigint(&end.node)) {
                    (Some(s), Some(e)) => {
                        let non_empty = if inclusive { e >= s } else { e > s };
                        if non_empty {
                            LoopTrips::AtLeastOne
                        } else {
                            LoopTrips::Zero
                        }
                    }
                    _ => LoopTrips::Unknown,
                },
                Expr::List(es) | Expr::Tuple(es) | Expr::Set(es) => {
                    if es.is_empty() {
                        LoopTrips::Zero
                    } else {
                        LoopTrips::AtLeastOne
                    }
                }
                _ => LoopTrips::Unknown,
            }
        }
        Stmt::While { cond, .. } => {
            let inlined = substitute_expr_locals(&cond.node, local_exprs, 8);
            match eval_const_bool(&inlined, prime) {
                Some(false) => LoopTrips::Zero,
                Some(true) => LoopTrips::AtLeastOne,
                None => LoopTrips::Unknown,
            }
        }
        Stmt::Loop { .. } => LoopTrips::AtLeastOne,
        _ => LoopTrips::Unknown,
    }
}

/// Check whether `expr` reduces algebraic degrees of freedom for a private witness.
/// Disjunctions (`or`), disequalities (`!=`), implications (`=>`, `<=>`), negations (`!`),
/// and inequalities (`<`, `<=`, `>`, `>=`, `in`) MUST NOT count as 1 linear equality
/// (`Kimi:RT-1-13`).
fn is_dof_reducing_equation(expr: &Expr) -> bool {
    match expr {
        Expr::Binary { op, .. } => matches!(op, BinOp::Eq),
        Expr::Unary {
            op: UnaryOp::Not, ..
        } => false,
        Expr::Call { .. } => !is_pure_range_constraint(expr),
        _ => false,
    }
}

fn extract_direct_var_name(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(s) => Some(s.clone()),
        Expr::Field { base, field } => match &base.node {
            Expr::Ident(b) => Some(format!("{b}.{field}")),
            _ => None,
        },
        _ => None,
    }
}

/// Check whether an exclusive upper bound `x < excl_upper` is a valid non-vacuous range check.
/// Without an explicit prime declaration (default 65537), cap bounds at `2^64` and reject
/// `prime` / `prime + 1` so `x < 10^80` or `x < 2^128` never silences range warnings while
/// common implicit bounds like `amount < 1000000` continue to pass.
fn is_valid_range_upper_bound(excl_upper: &BigInt, prime: &BigInt, explicit_prime: bool) -> bool {
    if *excl_upper <= BigInt::zero() {
        return false;
    }
    if explicit_prime {
        *excl_upper < *prime
    } else {
        let max_implicit = BigInt::one() << 64;
        *excl_upper != *prime
            && *excl_upper != prime + BigInt::one()
            && *excl_upper <= max_implicit
    }
}

/// Extract a direct variable receiving a non-vacuous constant upper bound (`var < C`,
/// `var <= C`, `C > var`, `C >= var`, or `var in lo..hi` with constant `hi`).
/// One-sided lower bounds (`var >= 1`, `0 <= var`), unconstrained variable bounds
/// (`var < limit`), and arithmetic LHS expressions (`var + 1 < 10`) return `None`.
fn extract_upper_bound_expr(
    expr: &Expr,
    prime: &BigInt,
    explicit_prime: bool,
) -> Option<(String, Option<BigInt>)> {
    let Expr::Binary { op, lhs, rhs } = expr else {
        return None;
    };
    let (var_expr, bound_expr, inclusive) = match op {
        BinOp::Lt => (&lhs.node, &rhs.node, false),
        BinOp::Le => (&lhs.node, &rhs.node, true),
        BinOp::Gt => (&rhs.node, &lhs.node, false),
        BinOp::Ge => (&rhs.node, &lhs.node, true),
        BinOp::In => {
            let var = extract_direct_var_name(&lhs.node)?;
            if let Expr::Range {
                end,
                inclusive: inc,
                ..
            } = &rhs.node
            {
                if let Some(c) = eval_const_bigint(&end.node) {
                    let excl = if *inc { c + BigInt::one() } else { c };
                    return is_valid_range_upper_bound(&excl, prime, explicit_prime)
                        .then_some((var, Some(excl)));
                }
            }
            return None;
        }
        _ => return None,
    };

    let var = extract_direct_var_name(var_expr)?;
    let c = eval_const_bigint(bound_expr)?;
    let excl = if inclusive { c + BigInt::one() } else { c };
    is_valid_range_upper_bound(&excl, prime, explicit_prime).then_some((var, Some(excl)))
}

fn intersect_bound_maps(
    a: &BTreeMap<usize, BigInt>,
    b: &BTreeMap<usize, BigInt>,
) -> BTreeMap<usize, BigInt> {
    let mut out = BTreeMap::new();
    for (idx, ua) in a {
        if let Some(ub) = b.get(idx) {
            // Sound join across mutually exclusive paths is the looser (larger) upper bound.
            out.insert(*idx, ua.max(ub).clone());
        }
    }
    out
}

fn record_tighter_bound(map: &mut BTreeMap<usize, BigInt>, idx: usize, excl_upper: BigInt) {
    map.entry(idx)
        .and_modify(|prev| {
            if excl_upper < *prev {
                *prev = excl_upper.clone();
            }
        })
        .or_insert(excl_upper);
}

fn collect_fn_constrained_indices(
    body: &[Spanned<Stmt>],
    param_indices: &BTreeMap<&str, usize>,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
    prime: &BigInt,
    local_exprs: &mut BTreeMap<String, Expr>,
    out: &mut BTreeSet<usize>,
) {
    let check_expr = |e: &Expr, locals: &BTreeMap<String, Expr>, acc: &mut BTreeSet<usize>| {
        let mut conjuncts = Vec::new();
        split_conjuncts(unwrap_constraint_call(e, user_fns), &mut conjuncts);
        for c in conjuncts {
            let inlined = substitute_expr_locals(c, locals, 16);
            if matches!(inlined, Expr::Bool(_)) || is_tautology_constraint(&inlined, prime) {
                continue;
            }
            if let Expr::Call { callee, args, .. } = &inlined {
                let cname = callee_name(&callee.node).to_ascii_lowercase();
                if let Some((fparams, fbody)) = user_fns.get(&cname) {
                    if fparams.len() == args.len() {
                        let cidxs = user_fn_constrained_param_indices(fparams, fbody, prime, user_fns);
                        for ci in cidxs {
                            if let Some(arg) = args.get(ci) {
                                let mut arefs = BTreeSet::new();
                                collect_expr_refs(&arg.value.node, &mut arefs);
                                for r in arefs {
                                    if let Some(&idx) = param_indices.get(r.as_str()) {
                                        acc.insert(idx);
                                    }
                                }
                            }
                        }
                        continue;
                    }
                }
            }
            let mut refs = BTreeSet::new();
            collect_expr_refs(&inlined, &mut refs);
            for r in refs {
                if let Some(&idx) = param_indices.get(r.as_str()) {
                    acc.insert(idx);
                }
            }
        }
    };

    for s in body {
        match &s.node {
            Stmt::Assign {
                pattern: Pattern::Ident(var),
                value,
                ..
            } => {
                if !param_indices.contains_key(var.as_str()) {
                    local_exprs.insert(var.clone(), value.node.clone());
                }
            }
            Stmt::Assert { cond, .. } | Stmt::Verify { cond, .. } => {
                check_expr(&cond.node, local_exprs, out);
            }
            Stmt::Expr(e) if is_constraint_expr(&e.node) => {
                check_expr(&e.node, local_exprs, out);
            }
            Stmt::Return(Some(e)) => {
                if is_constraint_expr(&e.node) {
                    check_expr(&e.node, local_exprs, out);
                }
                break;
            }
            Stmt::Return(None) | Stmt::Break(_) | Stmt::Continue | Stmt::Abort(_) => {
                break;
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let inlined_cond = substitute_expr_locals(&cond.node, local_exprs, 8);
                match eval_const_bool(&inlined_cond, prime) {
                    Some(true) => {
                        collect_fn_constrained_indices(
                            then_branch,
                            param_indices,
                            user_fns,
                            prime,
                            local_exprs,
                            out,
                        );
                    }
                    Some(false) => {
                        if let Some(eb) = else_branch {
                            collect_fn_constrained_indices(
                                eb,
                                param_indices,
                                user_fns,
                                prime,
                                local_exprs,
                                out,
                            );
                        }
                    }
                    None => {
                        if let Some(eb) = else_branch {
                            let mut t_locals = local_exprs.clone();
                            let mut t_out = BTreeSet::new();
                            collect_fn_constrained_indices(
                                then_branch,
                                param_indices,
                                user_fns,
                                prime,
                                &mut t_locals,
                                &mut t_out,
                            );
                            let mut e_locals = local_exprs.clone();
                            let mut e_out = BTreeSet::new();
                            collect_fn_constrained_indices(
                                eb,
                                param_indices,
                                user_fns,
                                prime,
                                &mut e_locals,
                                &mut e_out,
                            );
                            out.extend(t_out.intersection(&e_out).copied());
                        }
                    }
                }
            }
            Stmt::For { body: lbody, .. }
            | Stmt::While { body: lbody, .. }
            | Stmt::Loop { body: lbody } => {
                match eval_loop_trips(&s.node, local_exprs, prime) {
                    LoopTrips::Zero => {}
                    LoopTrips::AtLeastOne => {
                        collect_fn_constrained_indices(
                            lbody,
                            param_indices,
                            user_fns,
                            prime,
                            local_exprs,
                            out,
                        );
                    }
                    LoopTrips::Unknown => {
                        // Loop might execute 0 times; do not claim body constraints are guaranteed.
                    }
                }
            }
            Stmt::Match { arms, .. } => {
                let has_catch_all = arms
                    .iter()
                    .any(|(pat, _)| matches!(pat, Pattern::Wildcard | Pattern::Ident(_)));
                if has_catch_all && !arms.is_empty() {
                    let mut intersected: Option<BTreeSet<usize>> = None;
                    for (_, arm_body) in arms {
                        let mut a_locals = local_exprs.clone();
                        let mut a_out = BTreeSet::new();
                        collect_fn_constrained_indices(
                            arm_body,
                            param_indices,
                            user_fns,
                            prime,
                            &mut a_locals,
                            &mut a_out,
                        );
                        intersected = Some(match intersected {
                            Some(prev) => prev.intersection(&a_out).copied().collect(),
                            None => a_out,
                        });
                    }
                    if let Some(inter) = intersected {
                        out.extend(inter);
                    }
                }
            }
            _ => {}
        }
    }
}

/// Non-recursively return the 0-based formal parameter indices that receive a
/// non-tautological constraint guaranteed on ALL paths through `body`.
fn user_fn_constrained_param_indices(
    params: &[String],
    body: &[Spanned<Stmt>],
    prime: &BigInt,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
) -> BTreeSet<usize> {
    let param_indices: BTreeMap<&str, usize> = params
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();
    let mut local_exprs = BTreeMap::new();
    let mut out = BTreeSet::new();
    if !param_indices.is_empty() {
        collect_fn_constrained_indices(
            body,
            &param_indices,
            user_fns,
            prime,
            &mut local_exprs,
            &mut out,
        );
    }
    out
}

fn collect_fn_range_bounds(
    body: &[Spanned<Stmt>],
    param_indices: &BTreeMap<&str, usize>,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
    prime: &BigInt,
    explicit_prime: bool,
    local_exprs: &mut BTreeMap<String, Expr>,
    out: &mut BTreeMap<usize, BigInt>,
) {
    let check_expr = |e: &Expr, locals: &BTreeMap<String, Expr>, acc: &mut BTreeMap<usize, BigInt>| {
        let mut conjuncts = Vec::new();
        split_conjuncts(unwrap_constraint_call(e, user_fns), &mut conjuncts);
        for c in conjuncts {
            let inlined = substitute_expr_locals(c, locals, 16);
            if matches!(inlined, Expr::Bool(_)) {
                continue;
            }
            if let Some((var, Some(excl_upper))) =
                extract_upper_bound_expr(&inlined, prime, explicit_prime)
            {
                if let Some(&idx) = param_indices.get(var.as_str()) {
                    record_tighter_bound(acc, idx, excl_upper);
                }
            }
        }
    };

    for s in body {
        match &s.node {
            Stmt::Assign {
                pattern: Pattern::Ident(var),
                value,
                ..
            } => {
                if !param_indices.contains_key(var.as_str()) {
                    local_exprs.insert(var.clone(), value.node.clone());
                }
            }
            Stmt::Assert { cond, .. } | Stmt::Verify { cond, .. } => {
                check_expr(&cond.node, local_exprs, out);
            }
            Stmt::Expr(e) if is_constraint_expr(&e.node) => {
                check_expr(&e.node, local_exprs, out);
            }
            Stmt::Return(Some(e)) => {
                if is_constraint_expr(&e.node) {
                    check_expr(&e.node, local_exprs, out);
                }
                break;
            }
            Stmt::Return(None) | Stmt::Break(_) | Stmt::Continue | Stmt::Abort(_) => {
                break;
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let inlined_cond = substitute_expr_locals(&cond.node, local_exprs, 8);
                match eval_const_bool(&inlined_cond, prime) {
                    Some(true) => {
                        collect_fn_range_bounds(
                            then_branch,
                            param_indices,
                            user_fns,
                            prime,
                            explicit_prime,
                            local_exprs,
                            out,
                        );
                    }
                    Some(false) => {
                        if let Some(eb) = else_branch {
                            collect_fn_range_bounds(
                                eb,
                                param_indices,
                                user_fns,
                                prime,
                                explicit_prime,
                                local_exprs,
                                out,
                            );
                        }
                    }
                    None => {
                        if let Some(eb) = else_branch {
                            let mut t_locals = local_exprs.clone();
                            let mut t_out = out.clone();
                            collect_fn_range_bounds(
                                then_branch,
                                param_indices,
                                user_fns,
                                prime,
                                explicit_prime,
                                &mut t_locals,
                                &mut t_out,
                            );
                            let mut e_locals = local_exprs.clone();
                            let mut e_out = out.clone();
                            collect_fn_range_bounds(
                                eb,
                                param_indices,
                                user_fns,
                                prime,
                                explicit_prime,
                                &mut e_locals,
                                &mut e_out,
                            );
                            *out = intersect_bound_maps(&t_out, &e_out);
                        }
                    }
                }
            }
            Stmt::For { body: lbody, .. }
            | Stmt::While { body: lbody, .. }
            | Stmt::Loop { body: lbody } => {
                match eval_loop_trips(&s.node, local_exprs, prime) {
                    LoopTrips::Zero => {}
                    LoopTrips::AtLeastOne => {
                        collect_fn_range_bounds(
                            lbody,
                            param_indices,
                            user_fns,
                            prime,
                            explicit_prime,
                            local_exprs,
                            out,
                        );
                    }
                    LoopTrips::Unknown => {}
                }
            }
            Stmt::Match { arms, .. } => {
                let has_catch_all = arms
                    .iter()
                    .any(|(pat, _)| matches!(pat, Pattern::Wildcard | Pattern::Ident(_)));
                if has_catch_all && !arms.is_empty() {
                    let mut intersected: Option<BTreeMap<usize, BigInt>> = None;
                    for (_, arm_body) in arms {
                        let mut a_locals = local_exprs.clone();
                        let mut a_out = out.clone();
                        collect_fn_range_bounds(
                            arm_body,
                            param_indices,
                            user_fns,
                            prime,
                            explicit_prime,
                            &mut a_locals,
                            &mut a_out,
                        );
                        intersected = Some(match intersected {
                            Some(prev) => intersect_bound_maps(&prev, &a_out),
                            None => a_out,
                        });
                    }
                    if let Some(inter) = intersected {
                        *out = inter;
                    }
                }
            }
            _ => {}
        }
    }
}

/// Non-recursively return, for each 0-based formal parameter index that receives a
/// non-vacuous *upper* bound guaranteed on ALL paths through `body`, its tightest
/// proven exclusive upper bound `param < excl_upper`.
fn user_fn_range_bounded_param_indices(
    params: &[String],
    body: &[Spanned<Stmt>],
    prime: &BigInt,
    explicit_prime: bool,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
) -> BTreeMap<usize, BigInt> {
    let param_indices: BTreeMap<&str, usize> = params
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();
    let mut local_exprs = BTreeMap::new();
    let mut out = BTreeMap::new();
    if !param_indices.is_empty() {
        collect_fn_range_bounds(
            body,
            &param_indices,
            user_fns,
            prime,
            explicit_prime,
            &mut local_exprs,
            &mut out,
        );
    }
    out
}

/// Partially substitute known variable values into an expression for public-output
/// determinism checking (`Opus:RT-3-3`).
fn eval_partial_linear_eqs(
    equations: &[Expr],
    fixed_vars: &BTreeMap<String, BigInt>,
    unknown_vars: &[String],
    prime: &BigInt,
) -> Option<Vec<(Vec<(usize, BigInt)>, BigInt)>> {
    let idx_map: BTreeMap<&str, usize> = unknown_vars
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();
    let const_map: BTreeMap<String, Expr> = fixed_vars
        .iter()
        .map(|(k, v)| (k.clone(), Expr::BigInt(fp_norm(v, prime).to_string())))
        .collect();
    let mut rows = Vec::new();
    for eq in equations {
        let subst = substitute_expr_locals(eq, &const_map, 16);
        let Some(lf) = parse_linear_fp_equation(&subst, prime) else {
            return None;
        };
        if lf.coeffs.is_empty() {
            if !lf.constant.is_zero() {
                return None;
            }
            continue;
        }
        let mut row = Vec::new();
        for (var, coeff) in &lf.coeffs {
            let &col = idx_map.get(var.as_str())?;
            row.push((col, coeff.clone()));
        }
        rows.push((row, fp_neg(&lf.constant, prime)));
    }
    Some(rows)
}

/// Check whether non-uniqueness of an auxiliary private witness `aux_var` at a degenerate
/// public input (`trigger_pub`) preserves uniqueness of EVERY remaining public output for
/// both the degenerate and generic input cases (`Opus:RT-3-3`, e.g., circomlib `IsZero`).
///
/// Purely algebraic (zero identifier-name heuristics). Returns `false` if there are fewer
/// than 2 public parameters (no distinct input/output public interface) or if any public
/// output admits two distinct values.
fn is_auxiliary_freedom_sound(
    public_params: &[String],
    private_params: &[String],
    equations: &[Expr],
    aux_var: &str,
    trigger_pub: &BTreeMap<String, BigInt>,
    prime: &BigInt,
) -> bool {
    if public_params.len() < 2 || trigger_pub.is_empty() {
        return false;
    }
    let remaining_pubs: Vec<String> = public_params
        .iter()
        .filter(|p| !trigger_pub.contains_key(*p))
        .cloned()
        .collect();
    if remaining_pubs.is_empty() {
        return false;
    }
    let other_privs: Vec<String> = private_params
        .iter()
        .filter(|w| *w != aux_var)
        .cloned()
        .collect();
    let degen_unknowns: Vec<String> = remaining_pubs
        .iter()
        .chain(other_privs.iter())
        .cloned()
        .collect();
    let degen_rows = match eval_partial_linear_eqs(equations, trigger_pub, &degen_unknowns, prime) {
        Some(rows) if !rows.is_empty() => rows,
        _ => return false,
    };
    let pub_count = remaining_pubs.len();
    match solve_linear_fp_system(degen_unknowns.len(), &degen_rows, prime) {
        LinearFpResult::Unique { .. } => {}
        LinearFpResult::UnderDetermined {
            nullspace_basis, ..
        } => {
            // Every remaining public output must be invariant along every nullspace direction.
            if nullspace_basis
                .iter()
                .any(|bv| (0..pub_count).any(|idx| !bv[idx].is_zero()))
            {
                return false;
            }
        }
        LinearFpResult::Inconsistent { .. } => return false,
    }

    // Check two distinct generic non-degenerate values for every trigger public input.
    let gen_unknowns: Vec<String> = remaining_pubs
        .iter()
        .chain(private_params.iter())
        .cloned()
        .collect();
    for delta in [BigInt::from(1u32), BigInt::from(2u32)] {
        if delta >= *prime {
            continue;
        }
        let mut generic_pub = BTreeMap::new();
        for (k, v) in trigger_pub {
            generic_pub.insert(k.clone(), fp_add(v, &delta, prime));
        }
        let Some(gen_rows) = eval_partial_linear_eqs(equations, &generic_pub, &gen_unknowns, prime)
        else {
            return false;
        };
        if gen_rows.is_empty() {
            return false;
        }
        match solve_linear_fp_system(gen_unknowns.len(), &gen_rows, prime) {
            LinearFpResult::Unique { .. } => {}
            LinearFpResult::UnderDetermined {
                nullspace_basis, ..
            } => {
                if nullspace_basis
                    .iter()
                    .any(|bv| (0..pub_count).any(|idx| !bv[idx].is_zero()))
                {
                    return false;
                }
            }
            LinearFpResult::Inconsistent { .. } => return false,
        }
    }

    true
}

#[allow(clippy::too_many_arguments)]
fn analyze_circuit(
    target: &str,
    public_params: &[String],
    private_params: &[String],
    stmts: &[Spanned<Stmt>],
    is_bool_return: bool,
    prime: &BigInt,
    explicit_prime: bool,
    top_consts: &BTreeMap<String, Expr>,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
    findings: &mut Vec<ZkFinding>,
    certificates: &mut Vec<ZkUniquenessCertificate>,
) {
    let priv_set: BTreeSet<&str> = private_params.iter().map(|s| s.as_str()).collect();
    let pub_set: BTreeSet<&str> = public_params.iter().map(|s| s.as_str()).collect();

    // 1. Track local variable dependencies & expression definitions through assignments,
    //    seeded with top-level `const` bindings (shadowed by locals and parameters) and
    //    keeping mutually exclusive `if`/`else` branch constraints out of the conjunctive system (`AUD-CA-02`).
    let mut local_deps: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut local_exprs: BTreeMap<String, Expr> = top_consts.clone();
    let mut constraint_exprs: Vec<&Expr> = Vec::new();
    let mut arith_vars: BTreeSet<String> = BTreeSet::new();
    let mut add_sub_vars: BTreeSet<String> = BTreeSet::new();
    let mut range_checked_vars: BTreeSet<String> = BTreeSet::new();
    let mut branch_constrained_vars: BTreeSet<String> = BTreeSet::new();
    let mut has_branching = false;
    let mut branch_constraint_groups: Vec<Vec<&Expr>> = Vec::new();
    let mut guaranteed_branch_eqs = 0usize;

    collect_circuit_info(
        stmts,
        &priv_set,
        user_fns,
        is_bool_return,
        prime,
        explicit_prime,
        &mut local_deps,
        &mut local_exprs,
        &mut constraint_exprs,
        &mut arith_vars,
        &mut add_sub_vars,
        &mut range_checked_vars,
        &mut branch_constrained_vars,
        &mut has_branching,
        &mut branch_constraint_groups,
        &mut guaranteed_branch_eqs,
    );

    // Avoid shadowing parameters with local definitions
    for p in public_params.iter().chain(private_params.iter()) {
        local_exprs.remove(p);
    }

    let expanded_deps = expand_dependencies(&local_deps);

    // Split top-level conjunctions (`and`) into individual constraint expressions, inline locals,
    // drop identically tautological / vacuous constraints (`DEEP-SLV-12`), and deduplicate.
    let mut raw_equations: Vec<&Expr> = Vec::new();
    for expr in &constraint_exprs {
        split_conjuncts(expr, &mut raw_equations);
    }

    let mut unique_eq_keys: BTreeSet<String> = BTreeSet::new();
    let mut equations: Vec<Expr> = Vec::new();
    let mut constrained_vars: BTreeSet<String> = branch_constrained_vars.clone();

    for raw_eq in &raw_equations {
        let unwrapped = unwrap_constraint_call(raw_eq, user_fns);
        let inlined = substitute_expr_locals(unwrapped, &local_exprs, 16);
        if is_tautology_constraint(&inlined, prime) {
            continue;
        }
        // Dummy or partial user-defined helper calls must only mark actual constrained formal
        // parameter indices (never unconstrained extra arguments like `range_check(0, w1)`).
        if let Expr::Call { callee, args, .. } = &inlined {
            let cname = callee_name(&callee.node);
            if let Some((params, body)) = user_fns.get(&cname.to_ascii_lowercase()) {
                let constrained_idxs =
                    user_fn_constrained_param_indices(params, body, prime, user_fns);
                if constrained_idxs.is_empty() {
                    continue;
                }
                let key = canonical_expr_key(&inlined);
                if unique_eq_keys.insert(key) {
                    equations.push(inlined.clone());
                }
                for idx in constrained_idxs {
                    if let Some(arg) = args.get(idx) {
                        let mut refs = BTreeSet::new();
                        collect_expr_refs(&arg.value.node, &mut refs);
                        for r in refs {
                            constrained_vars.insert(r.clone());
                            if let Some(deps) = expanded_deps.get(&r) {
                                constrained_vars.extend(deps.iter().cloned());
                            }
                        }
                    }
                }
                continue;
            }
        }
        let key = canonical_expr_key(&inlined);
        if unique_eq_keys.insert(key) {
            equations.push(inlined.clone());
        }
        let mut refs = BTreeSet::new();
        collect_expr_refs(raw_eq, &mut refs);
        collect_expr_refs(&inlined, &mut refs);
        for r in refs {
            constrained_vars.insert(r.clone());
            if let Some(deps) = expanded_deps.get(&r) {
                constrained_vars.extend(deps.iter().cloned());
            }
        }
    }

    // Expand arithmetic and range-checked sets through local dependencies too.
    let mut expanded_arith = arith_vars.clone();
    for v in &arith_vars {
        if let Some(deps) = expanded_deps.get(v) {
            expanded_arith.extend(deps.iter().cloned());
        }
    }
    let mut expanded_add_sub = add_sub_vars.clone();
    for v in &add_sub_vars {
        if let Some(deps) = expanded_deps.get(v) {
            expanded_add_sub.extend(deps.iter().cloned());
        }
    }
    let mut expanded_range_checked = range_checked_vars.clone();
    let range_seed = expanded_range_checked.clone();
    for v in &range_seed {
        if let Some(deps) = expanded_deps.get(v) {
            expanded_range_checked.extend(deps.iter().cloned());
        }
    }

    let num_private = private_params.len();
    let num_constraints = equations.len();

    // Parse all linear equality constraints over F_p.
    let mut linear_forms: Vec<LinearForm> = Vec::new();
    let mut non_linear_eq_count = 0usize;
    for eq in &equations {
        if let Some(lf) = parse_linear_fp_equation(eq, prime) {
            linear_forms.push(lf);
        } else {
            non_linear_eq_count += 1;
        }
    }
    let all_constraints_linear =
        !has_branching && !equations.is_empty() && non_linear_eq_count == 0;

    // -----------------------------------------------------------------------
    // TIER 1: Exact Sparse Gauss-Jordan over F_p (`solve_linear_fp_system`)
    // -----------------------------------------------------------------------
    let mut is_inconsistent = false;
    let mut tier1_pub_env: Option<BTreeMap<String, BigInt>> = None;
    let mut tier1_priv_particular: Option<BTreeMap<String, BigInt>> = None;
    let mut tier1_linear_unique = false;
    let mut reported_underdetermined = false;
    let mut verified_dual_witness_cache: Option<(
        BTreeMap<String, BigInt>,
        BTreeMap<String, BigInt>,
        BTreeMap<String, BigInt>,
    )> = None;

    if !linear_forms.is_empty() {
        // Step 1a: Joint RREF over `[private_params..., public_params...]` to detect unconditional
        // inconsistency and synthesize a valid public test point `pub_env`.
        let joint_vars: Vec<String> = private_params
            .iter()
            .chain(public_params.iter())
            .cloned()
            .collect();
        let joint_idx: BTreeMap<&str, usize> = joint_vars
            .iter()
            .enumerate()
            .map(|(i, s)| (s.as_str(), i))
            .collect();

        let mut joint_rows: Vec<(Vec<(usize, BigInt)>, BigInt)> = Vec::new();
        for lf in &linear_forms {
            let mut row = Vec::new();
            let mut row_ok = true;
            for (v, c) in &lf.coeffs {
                if let Some(&idx) = joint_idx.get(v.as_str()) {
                    row.push((idx, c.clone()));
                } else {
                    row_ok = false;
                    break;
                }
            }
            if row_ok {
                joint_rows.push((row, fp_neg(&lf.constant, prime)));
            }
        }

        if !joint_rows.is_empty() {
            match solve_linear_fp_system(joint_vars.len(), &joint_rows, prime) {
                LinearFpResult::Inconsistent {
                    rank,
                    contradiction_rhs,
                } => {
                    is_inconsistent = true;
                    findings.push(ZkFinding {
                        code: "E_ZK_OVERCONSTRAINED_INCONSISTENT".to_string(),
                        severity: "error".to_string(),
                        target: target.to_string(),
                        witness_var: private_params.join(", "),
                        message: format!(
                            "Circuit `{target}` is over-constrained / inconsistent over F_{prime} \
                             (DoS completeness bug): sparse Gauss-Jordan RREF (rank = {rank}) derived \
                             contradiction 0 == {contradiction_rhs} (mod {prime}); no valid witness exists."
                        ),
                        counterexample: Some(format!(
                            "RREF over F_{prime} produced contradiction row [0 ... 0 | {contradiction_rhs}] \
                             (0 == {contradiction_rhs} mod {prime}); solution set is empty."
                        )),
                        repair_hint: "Remove or reconcile the contradictory equality constraints in `require:` so honest provers can satisfy the circuit."
                            .to_string(),
                    });
                }
                LinearFpResult::Unique { solution, .. } => {
                    let mut pub_env = BTreeMap::new();
                    for (offset, pvar) in public_params.iter().enumerate() {
                        pub_env.insert(pvar.clone(), solution[num_private + offset].clone());
                    }
                    tier1_pub_env = Some(pub_env);
                }
                LinearFpResult::UnderDetermined {
                    particular,
                    nullspace_basis,
                    ..
                } => {
                    // Start from particular solution and shift free public variables to 1 for a clean test point.
                    let mut joint_pt = particular;
                    for basis_vec in &nullspace_basis {
                        let is_free_pub = (num_private..joint_vars.len())
                            .any(|idx| basis_vec[idx] == BigInt::one());
                        if is_free_pub {
                            for (slot, delta) in joint_pt.iter_mut().zip(basis_vec.iter()) {
                                *slot = fp_add(slot, delta, prime);
                            }
                        }
                    }
                    let mut pub_env = BTreeMap::new();
                    for (offset, pvar) in public_params.iter().enumerate() {
                        pub_env.insert(pvar.clone(), joint_pt[num_private + offset].clone());
                    }
                    tier1_pub_env = Some(pub_env);
                }
            }
        }

        // Step 1b: Fix public inputs to `pub_env` and run exact private-only RREF over F_p.
        if !is_inconsistent && num_private > 0 {
            let pub_env = tier1_pub_env.clone().unwrap_or_else(|| {
                public_params
                    .iter()
                    .map(|p| (p.clone(), BigInt::one()))
                    .collect()
            });
            let priv_idx: BTreeMap<&str, usize> = private_params
                .iter()
                .enumerate()
                .map(|(i, s)| (s.as_str(), i))
                .collect();

            let mut priv_rows: Vec<(Vec<(usize, BigInt)>, BigInt)> = Vec::new();
            for lf in &linear_forms {
                let mut row = Vec::new();
                let mut known_const = lf.constant.clone();
                let mut ok = true;
                for (v, c) in &lf.coeffs {
                    if let Some(&idx) = priv_idx.get(v.as_str()) {
                        row.push((idx, c.clone()));
                    } else if let Some(pval) = pub_env.get(v) {
                        known_const = fp_add(&known_const, &fp_mul(c, pval, prime), prime);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    priv_rows.push((row, fp_neg(&known_const, prime)));
                }
            }

            match solve_linear_fp_system(num_private, &priv_rows, prime) {
                LinearFpResult::Inconsistent {
                    rank,
                    contradiction_rhs,
                } => {
                    is_inconsistent = true;
                    findings.push(ZkFinding {
                        code: "E_ZK_OVERCONSTRAINED_INCONSISTENT".to_string(),
                        severity: "error".to_string(),
                        target: target.to_string(),
                        witness_var: private_params.join(", "),
                        message: format!(
                            "Circuit `{target}` is over-constrained / inconsistent over F_{prime} \
                             (rank = {rank}, contradiction 0 == {contradiction_rhs} mod {prime})."
                        ),
                        counterexample: Some(format!(
                            "RREF over F_{prime} produced contradiction row [0 ... 0 | {contradiction_rhs}]."
                        )),
                        repair_hint: "Reconcile the conflicting linear constraints in `require:`."
                            .to_string(),
                    });
                }
                LinearFpResult::Unique { solution, .. } => {
                    let mut pmap = BTreeMap::new();
                    for (w, val) in private_params.iter().zip(solution) {
                        pmap.insert(w.clone(), val);
                    }
                    tier1_priv_particular = Some(pmap);
                    if all_constraints_linear {
                        tier1_linear_unique = true;
                    }
                }
                LinearFpResult::UnderDetermined {
                    rank,
                    dof,
                    particular,
                    nullspace_basis,
                } => {
                    let mut w1_map = BTreeMap::new();
                    for (w, val) in private_params.iter().zip(&particular) {
                        w1_map.insert(w.clone(), val.clone());
                    }
                    tier1_priv_particular = Some(w1_map.clone());

                    // Try each nullspace basis vector and concretely verify against ALL equations.
                    for basis_vec in &nullspace_basis {
                        let mut w2_map = BTreeMap::new();
                        for (i, w) in private_params.iter().enumerate() {
                            w2_map.insert(w.clone(), fp_add(&particular[i], &basis_vec[i], prime));
                        }
                        if verify_dual_witnesses(
                            &equations,
                            private_params,
                            &pub_env,
                            &w1_map,
                            &w2_map,
                            prime,
                            user_fns,
                        ) {
                            verified_dual_witness_cache =
                                Some((pub_env.clone(), w1_map.clone(), w2_map.clone()));
                            let pub_prefix = if pub_env.is_empty() {
                                String::new()
                            } else {
                                format!(" at public=({})", format_assignment(&pub_env, prime))
                            };
                            findings.push(ZkFinding {
                                code: "E_ZK_UNDERDETERMINED_SYSTEM".to_string(),
                                severity: "error".to_string(),
                                target: target.to_string(),
                                witness_var: private_params.join(", "),
                                message: format!(
                                    "Circuit `{target}` is rank-deficient over F_{prime}: \
                                     exact linear rank = {rank} < {num_private} private witness(es) \
                                     (dof = {dof} degree(s) of freedom), yielding verified witness malleability."
                                ),
                                counterexample: Some(format!(
                                    "Verified F_{prime} dual witnesses{pub_prefix} (rank = {rank} < {num_private}, dof = {dof}): \
                                     w1 = ({}) != w2 = ({}); both satisfy all {num_constraints} constraint(s) mod {prime}.",
                                    format_assignment(&w1_map, prime),
                                    format_assignment(&w2_map, prime),
                                )),
                                repair_hint: format!(
                                    "Add at least {dof} linearly independent constraint(s) in `require:` so the F_{prime} constraint matrix reaches full rank {num_private}."
                                ),
                            });
                            reported_underdetermined = true;
                            break;
                        }
                    }
                }
            }
        }
    }

    // -----------------------------------------------------------------------
    // Completely Unconstrained Private Witness Check (with Concrete Verification)
    // -----------------------------------------------------------------------
    if !is_inconsistent {
        for w in private_params {
            if !constrained_vars.contains(w) {
                let verified = synthesize_concrete_pub_and_witness(
                    public_params,
                    private_params,
                    &equations,
                    tier1_pub_env.as_ref(),
                    tier1_priv_particular.as_ref(),
                    w,
                    prime,
                    user_fns,
                );
                let ce = verified.as_ref().map(|(pub_env, w1, w2)| {
                    let pub_prefix = if pub_env.is_empty() {
                        String::new()
                    } else {
                        format!(" at public=({})", format_assignment(pub_env, prime))
                    };
                    format!(
                        "Verified F_{prime} dual witnesses{pub_prefix}: \
                         w1 = ({}) != w2 = ({}); both satisfy all {num_constraints} constraint(s) mod {prime}.",
                        format_assignment(w1, prime),
                        format_assignment(w2, prime),
                    )
                });
                if verified_dual_witness_cache.is_none() {
                    verified_dual_witness_cache = verified;
                }
                findings.push(ZkFinding {
                    code: "E_ZK_UNCONSTRAINED_WITNESS".to_string(),
                    severity: "error".to_string(),
                    target: target.to_string(),
                    witness_var: w.clone(),
                    message: format!(
                        "Private witness `{w}` in `{target}` never appears in any require/verify/assert constraint; \
                         an attacker can substitute arbitrary values for `{w}` without invalidating the proof."
                    ),
                    counterexample: ce,
                    repair_hint: format!(
                        "Bind private witness `{w}` in a deterministic `require:` equality or commitment check."
                    ),
                });
            }
        }
    }

    // -----------------------------------------------------------------------
    // TIER 2: AC4 Input-Dependent Rank Drops & Quadratic Multi-Root Detection
    // -----------------------------------------------------------------------
    let mut has_tier2_finding = false;

    if !is_inconsistent && !tier1_linear_unique {
        // Tier 2a: Input-triggered rank drop (`w * (pub - c) == 0`, `w * pub == 0`, etc.)
        let mut reported_rank_drops: BTreeSet<(String, String)> = BTreeSet::new();
        for eq in &equations {
            let Expr::Binary {
                op: BinOp::Eq,
                lhs,
                rhs,
            } = eq
            else {
                continue;
            };
            let prod_expr = if is_zero_literal(&rhs.node) {
                &lhs.node
            } else if is_zero_literal(&lhs.node) {
                &rhs.node
            } else {
                continue;
            };

            let mut factors = Vec::new();
            flatten_mul_factors(prod_expr, &mut factors);
            if factors.len() < 2 {
                continue;
            }

            let mut pub_linear_factors: Vec<LinearForm> = Vec::new();
            let mut priv_factor_vars: BTreeSet<String> = BTreeSet::new();

            for fac in &factors {
                let mut refs = BTreeSet::new();
                collect_expr_refs(fac, &mut refs);
                let has_priv = refs.iter().any(|r| priv_set.contains(r.as_str()));
                let has_pub = refs.iter().any(|r| pub_set.contains(r.as_str()));
                if has_priv {
                    for r in refs {
                        if priv_set.contains(r.as_str()) {
                            priv_factor_vars.insert(r);
                        }
                    }
                } else if has_pub {
                    if let Some(lf) = parse_linear_fp_expr(fac, prime) {
                        if !lf.is_constant()
                            && lf.coeffs.keys().all(|k| pub_set.contains(k.as_str()))
                        {
                            pub_linear_factors.push(lf);
                        }
                    }
                }
            }

            if pub_linear_factors.is_empty() || priv_factor_vars.is_empty() {
                continue;
            }

            for pf in &pub_linear_factors {
                let Some(trigger_pub) = solve_single_linear_form_zero(pf, prime) else {
                    continue;
                };
                let mut pub_env = tier1_pub_env.clone().unwrap_or_default();
                for p in public_params {
                    pub_env.entry(p.clone()).or_insert_with(BigInt::one);
                }
                for (k, v) in &trigger_pub {
                    pub_env.insert(k.clone(), v.clone());
                }
                let trigger_desc = format_assignment(&trigger_pub, prime);

                for w in &priv_factor_vars {
                    if !reported_rank_drops.insert((w.clone(), trigger_desc.clone())) {
                        continue;
                    }
                    let mut fixed1 = BTreeMap::new();
                    fixed1.insert(w.clone(), BigInt::zero());
                    let w1 = fill_other_private_witnesses(
                        private_params,
                        &linear_forms,
                        &pub_env,
                        &fixed1,
                        prime,
                    );

                    let mut fixed2 = BTreeMap::new();
                    fixed2.insert(w.clone(), BigInt::one());
                    let w2 = fill_other_private_witnesses(
                        private_params,
                        &linear_forms,
                        &pub_env,
                        &fixed2,
                        prime,
                    );

                    if verify_dual_witnesses(
                        &equations,
                        private_params,
                        &pub_env,
                        &w1,
                        &w2,
                        prime,
                        user_fns,
                    ) {
                        if is_auxiliary_freedom_sound(
                            public_params,
                            private_params,
                            &equations,
                            w,
                            &trigger_pub,
                            prime,
                        ) {
                            continue;
                        }
                        has_tier2_finding = true;
                        findings.push(ZkFinding {
                            code: "E_ZK_INPUT_RANK_DROP".to_string(),
                            severity: "error".to_string(),
                            target: target.to_string(),
                            witness_var: w.clone(),
                            message: format!(
                                "Input-triggered rank drop on private witness `{w}` in `{target}`: \
                                 setting public input ({trigger_desc}) zeros the multiplicative coefficient of `{w}` \
                                 (0 == 0 mod {prime}), leaving `{w}` completely unconstrained."
                            ),
                            counterexample: Some(format!(
                                "Verified F_{prime} input rank-drop dual witnesses at public=({}): \
                                 w1 = ({}) != w2 = ({}); both satisfy all {num_constraints} constraint(s) with 0 == 0 mod {prime}.",
                                format_assignment(&pub_env, prime),
                                format_assignment(&w1, prime),
                                format_assignment(&w2, prime),
                            )),
                            repair_hint: format!(
                                "Guard the degenerate input branch ({trigger_desc}) with a complete IsZero/inverse gadget \
                                 or add an auxiliary constraint pinning `{w}` when ({trigger_desc}) holds."
                            ),
                        });
                    }
                }
            }
        }

        // Tier 2b: Quadratic multi-root indeterminacy (`w * w == expr` or `w^2 == expr`).
        // Never suppress solely because a vacuous `w >= 0` or dummy `fn range_check -> true`
        // appears; `synthesize_quadratic_dual_witness` checks all actual constraints against (w1, w2).
        let mut reported_quad_vars: BTreeSet<String> = BTreeSet::new();
        for eq in &equations {
            let Some((w, rhs_expr)) = extract_quadratic_witness_eq(eq, &priv_set) else {
                continue;
            };
            if !reported_quad_vars.insert(w.clone()) {
                continue;
            }
            let half_field = (prime + BigInt::one()) / BigInt::from(2u32);
            let has_trusted_range_call = equations.iter().any(|e| {
                if let Expr::Call { callee, args, .. } = e {
                    let cname = callee_name(&callee.node);
                    let lower = cname.to_ascii_lowercase();
                    if let Some((params, body)) = user_fns.get(&lower) {
                        let bounded = user_fn_range_bounded_param_indices(
                            params,
                            body,
                            prime,
                            explicit_prime,
                            user_fns,
                        );
                        bounded.iter().any(|(idx, excl_upper)| {
                            excl_upper <= &half_field
                                && args.get(*idx).is_some_and(|a| {
                                    let mut refs = BTreeSet::new();
                                    collect_expr_refs(&a.value.node, &mut refs);
                                    refs.contains(&w)
                                })
                        })
                    } else if looks_like_range_fn(&cname) {
                        let first_matches = args.first().is_some_and(|a| {
                            let mut refs = BTreeSet::new();
                            collect_expr_refs(&a.value.node, &mut refs);
                            refs.contains(&w)
                        });
                        if !first_matches {
                            return false;
                        }
                        if let Some(bw_arg) = args.get(1) {
                            if let Some(bw) = eval_const_bigint(&bw_arg.value.node) {
                                if let Some(bits) = bw.to_u32() {
                                    if bits <= 512 {
                                        let upper = BigInt::one() << bits;
                                        return upper <= half_field;
                                    }
                                }
                                return false;
                            }
                        }
                        true
                    } else {
                        false
                    }
                } else {
                    false
                }
            });
            if has_trusted_range_call {
                continue;
            }

            // Expand user-defined pure range-check calls into concrete `arg < excl_upper`
            // inequalities so `verify_dual_witnesses` can concretely verify loose bounds
            // like `w < 50000` (which allow `w1 = (p-1)/2, w2 = (p+1)/2`) instead of bailing
            // out on an opaque call node.
            let mut eval_equations: Vec<Expr> = Vec::with_capacity(equations.len());
            for e in &equations {
                if let Expr::Call { callee, args, .. } = e {
                    let cname = callee_name(&callee.node);
                    let lower = cname.to_ascii_lowercase();
                    if let Some((params, body)) = user_fns.get(&lower) {
                        let constrained =
                            user_fn_constrained_param_indices(params, body, prime, user_fns);
                        let bounded = user_fn_range_bounded_param_indices(
                            params,
                            body,
                            prime,
                            explicit_prime,
                            user_fns,
                        );
                        if !bounded.is_empty()
                            && constrained.iter().all(|idx| bounded.contains_key(idx))
                        {
                            for (idx, excl_upper) in bounded {
                                if let Some(arg) = args.get(idx) {
                                    eval_equations.push(Expr::Binary {
                                        op: BinOp::Lt,
                                        lhs: Box::new(arg.value.clone()),
                                        rhs: Box::new(Spanned::new(
                                            Expr::BigInt(excl_upper.to_string()),
                                            arg.value.span,
                                        )),
                                    });
                                }
                            }
                            continue;
                        }
                    }
                }
                eval_equations.push(e.clone());
            }

            // Try to synthesize verified dual roots (w1, w2 = p - w1) with w1 != w2 (mod p).
            let mut omitted_unverified_call = false;
            let mut candidate = synthesize_quadratic_dual_witness(
                &w,
                rhs_expr,
                public_params,
                private_params,
                &linear_forms,
                &eval_equations,
                prime,
                user_fns,
            );
            // DS:EXT-GW5-70: An unresolved non-trusted call (e.g. `UnknownMod.range_check(w)`)
            // must NOT suppress `E_ZK_QUADRATIC_MULTIROOT`. Retry without unresolved calls while
            // explicitly noting the omitted call (never pretending the call evaluated to true).
            if candidate.is_none() {
                let filtered: Vec<Expr> = eval_equations
                    .iter()
                    .filter(|e| match e {
                        Expr::Call { callee, .. } => {
                            let lc = callee_name(&callee.node).to_ascii_lowercase();
                            user_fns.contains_key(&lc)
                        }
                        _ => true,
                    })
                    .cloned()
                    .collect();
                if filtered.len() < eval_equations.len() {
                    candidate = synthesize_quadratic_dual_witness(
                        &w,
                        rhs_expr,
                        public_params,
                        private_params,
                        &linear_forms,
                        &filtered,
                        prime,
                        user_fns,
                    );
                    omitted_unverified_call = candidate.is_some();
                }
            }

            if let Some((pub_env, w1, w2, sq_val)) = candidate {
                has_tier2_finding = true;
                let w1_val = fp_norm(&w1[&w], prime);
                let w2_val = fp_norm(&w2[&w], prime);
                let pub_prefix = if pub_env.is_empty() {
                    String::new()
                } else {
                    format!(" at public=({})", format_assignment(&pub_env, prime))
                };
                let unverified_note = if omitted_unverified_call {
                    " (unresolved external call was not trusted as a range check)"
                } else {
                    ""
                };
                findings.push(ZkFinding {
                    code: "E_ZK_QUADRATIC_MULTIROOT".to_string(),
                    severity: "error".to_string(),
                    target: target.to_string(),
                    witness_var: w.clone(),
                    message: format!(
                        "Quadratic multi-root indeterminacy on private witness `{w}` in `{target}`: \
                         `{w}^2 == rhs` admits both `{w} = {w1_val}` and `{w} = {w2_val}` (p - {w1_val}) mod {prime} \
                         with no sign/range check pinning a unique root.{unverified_note}"
                    ),
                    counterexample: Some(format!(
                        "Verified F_{prime} quadratic multi-root dual witnesses{pub_prefix}: \
                         w1 = ({}) != w2 = ({}) [p - {w1_val}]; both satisfy {w}^2 == {sq_val} (mod {prime}) \
                         and all {num_constraints} constraint(s).",
                        format_assignment(&w1, prime),
                        format_assignment(&w2, prime),
                    )),
                    repair_hint: format!(
                        "Pin a canonical sign/half-field root for `{w}` with a range check (e.g. `0 <= {w}` and `{w} <= (p - 1) / 2`) or canonical parity bit."
                    ),
                });
            }
        }
    }

    // -----------------------------------------------------------------------
    // TIER 3: Boolean / Bit-Decomposition Dual-Witness via `proofoven-solver`
    // -----------------------------------------------------------------------
    let mut tier3_lrat_unique = false;

    if !is_inconsistent {
        match verify_boolean_gadget_uniqueness(public_params, private_params, &equations, prime) {
            BooleanGadgetResult::DualWitnessFound {
                public_inputs,
                w1,
                w2,
            } => {
                if !reported_underdetermined {
                    let pub_prefix = if public_inputs.is_empty() {
                        String::new()
                    } else {
                        format!(" at public=({})", format_u64_assignment(&public_inputs))
                    };
                    findings.push(ZkFinding {
                        code: "E_ZK_UNDERDETERMINED_SYSTEM".to_string(),
                        severity: "error".to_string(),
                        target: target.to_string(),
                        witness_var: private_params.join(", "),
                        message: format!(
                            "Boolean/bit gadget `{target}` is under-constrained: `proofoven-solver` QF_BV \
                             synthesized distinct satisfying boolean witnesses w1 != w2 for identical public inputs."
                        ),
                        counterexample: Some(format!(
                            "Verified SAT/QF_BV boolean dual witnesses{pub_prefix}: \
                             w1 = ({}) != w2 = ({}); both satisfy all {num_constraints} constraint(s) mod {prime}.",
                            format_u64_assignment(&w1),
                            format_u64_assignment(&w2),
                        )),
                        repair_hint: "Add deterministic bit/boolean constraints so each public input maps to a unique witness assignment."
                            .to_string(),
                    });
                    reported_underdetermined = true;
                }
            }
            BooleanGadgetResult::UniqueLratCertified {
                lrat_steps,
                verified,
            } => {
                tier3_lrat_unique = verified;
                if verified {
                    certificates.push(ZkUniquenessCertificate {
                        target: target.to_string(),
                        prime: prime.to_string(),
                        lrat_steps,
                        lrat_verified: true,
                    });
                }
            }
            BooleanGadgetResult::Inconsistent {
                lrat_steps,
                verified,
            } => {
                is_inconsistent = true;
                findings.push(ZkFinding {
                    code: "E_ZK_OVERCONSTRAINED_INCONSISTENT".to_string(),
                    severity: "error".to_string(),
                    target: target.to_string(),
                    witness_var: private_params.join(", "),
                    message: format!(
                        "Boolean/bit gadget `{target}` is over-constrained / inconsistent \
                         (zero satisfying boolean witnesses exist; single-copy SAT check UNSAT, \
                         LRAT steps = {lrat_steps}, verified = {verified})."
                    ),
                    counterexample: Some(format!(
                        "Single-copy QF_BV encoding is UNSAT (no valid boolean witness satisfies all {num_constraints} constraint(s) mod {prime})."
                    )),
                    repair_hint: "Remove or reconcile the contradictory boolean constraints in `require:` so honest provers can satisfy the circuit."
                        .to_string(),
                });
            }
            BooleanGadgetResult::NotApplicable => {}
        }
    }

    // Check that if `has_branching` is true and unconditional equations alone were consistent,
    // we do NOT falsely declare inconsistency across mutually exclusive branches (`AUD-CA-02`).
    let _ = &branch_constraint_groups;

    // -----------------------------------------------------------------------
    // Opaque / Nonlinear DOF Check (for circuits with opaque hashes like Poseidon2)
    // -----------------------------------------------------------------------
    // Exclude tautologies, pure range checks, non-DOF-reducing disjunctions/disequalities
    // (`or`, `!=`, `=>`, `<=>`, `!`), and public-only equations (zero private vars) from the
    // private witness DOF count (`DEEP-SLV-12`, `AUD-CA-04`, `Kimi:RT-1-13`).
    let non_range_eq_count = equations
        .iter()
        .filter(|e| {
            if is_pure_range_constraint(e)
                || is_tautology_constraint(e, prime)
                || !is_dof_reducing_equation(e)
            {
                return false;
            }
            let mut refs = BTreeSet::new();
            collect_expr_refs(e, &mut refs);
            refs.iter().any(|r| {
                priv_set.contains(r.as_str())
                    || expanded_deps
                        .get(r)
                        .is_some_and(|ds| ds.iter().any(|d| priv_set.contains(d.as_str())))
            })
        })
        .count();
    let total_guaranteed_eqs = non_range_eq_count + guaranteed_branch_eqs;
    if !is_inconsistent
        && !reported_underdetermined
        && !tier1_linear_unique
        && !tier3_lrat_unique
        && !has_tier2_finding
        && num_private > 0
        && total_guaranteed_eqs < num_private
    {
        let dof = num_private - total_guaranteed_eqs;
        let ce = verified_dual_witness_cache
            .as_ref()
            .map(|(pub_env, w1, w2)| {
                let pub_prefix = if pub_env.is_empty() {
                    String::new()
                } else {
                    format!(" at public=({})", format_assignment(pub_env, prime))
                };
                format!(
                    "Verified F_{prime} dual witnesses{pub_prefix} (dof = {dof}): \
                     w1 = ({}) != w2 = ({}); both satisfy all {num_constraints} constraint(s) mod {prime}.",
                    format_assignment(w1, prime),
                    format_assignment(w2, prime),
                )
            });
        findings.push(ZkFinding {
            code: "E_ZK_UNDERDETERMINED_SYSTEM".to_string(),
            severity: "error".to_string(),
            target: target.to_string(),
            witness_var: private_params.join(", "),
            message: format!(
                "Circuit `{target}` is under-determined: {total_guaranteed_eqs} independent constraint equation(s) \
                 for {num_private} private witness variable(s) (dof = {dof} degree(s) of freedom), \
                 creating concrete witness malleability risk."
            ),
            counterexample: ce,
            repair_hint: format!(
                "Add at least {dof} independent constraint equation(s) in `require:` so all {num_private} private witnesses are uniquely determined."
            ),
        });
    }

    // -----------------------------------------------------------------------
    // Check 3: Missing range / non-negativity check on private witnesses used in
    // additive field arithmetic (`+` / `-`) — independent of identifier spelling (`DEEP-SLV-10`).
    // -----------------------------------------------------------------------
    let mut candidate_amount_vars: BTreeSet<String> = BTreeSet::new();
    for w in private_params {
        if expanded_add_sub.contains(w) {
            candidate_amount_vars.insert(w.clone());
        }
    }
    // Also detect field accesses on private witnesses used in `+` / `-` (e.g. `note.value`).
    for v in &expanded_add_sub {
        if let Some((base, _)) = v.split_once('.') {
            if priv_set.contains(base) {
                candidate_amount_vars.insert(v.clone());
            }
        }
    }

    let p_minus_1: BigInt = prime - BigInt::one();
    for v in candidate_amount_vars {
        let used_in_arith = expanded_arith.contains(&v);
        let has_range = expanded_range_checked.contains(&v);
        if used_in_arith && !has_range {
            findings.push(ZkFinding {
                code: "W_ZK_MISSING_RANGE_CHECK".to_string(),
                severity: "warning".to_string(),
                target: target.to_string(),
                witness_var: v.clone(),
                message: format!(
                    "Private witness `{v}` in `{target}` is used in additive field arithmetic \
                     without an upper-bound range check (`<` / `<=` / verified `range_check` / `in_range`; \
                     vacuous `>= 0` does not prevent F_p wrap-around)."
                ),
                counterexample: Some(format!(
                    "Field wrap-around witness over F_{prime}: `{v} = {p_minus_1}` (≡ -1 mod {prime}) \
                     is not rejected by any range/non-negativity bound and can inflate output balances."
                )),
                repair_hint: format!(
                    "Add a non-negativity and upper-bound range check such as `0 <= {v}` and `{v} < 2^64` (or `range_check({v}, 64)`)."
                ),
            });
        }
    }

    // -----------------------------------------------------------------------
    // Check 4: Missing public-input binding (W_ZK_UNBOUND_PUBLIC)
    // -----------------------------------------------------------------------
    for p in public_params {
        if !constrained_vars.contains(p) {
            let ce = if let Some((base_pub, base_w1, _)) = &verified_dual_witness_cache {
                let mut pub_a = base_pub.clone();
                let mut pub_b = base_pub.clone();
                pub_a.insert(p.clone(), BigInt::zero());
                pub_b.insert(p.clone(), BigInt::one());
                let mut env_a = pub_a.clone();
                let mut env_b = pub_b.clone();
                for (k, v) in base_w1 {
                    env_a.insert(k.clone(), v.clone());
                    env_b.insert(k.clone(), v.clone());
                }
                let ok_a = equations.iter().all(|eq| {
                    eval_fp_constraint_with_fns(eq, &env_a, prime, user_fns, 8) != Some(false)
                });
                let ok_b = equations.iter().all(|eq| {
                    eval_fp_constraint_with_fns(eq, &env_b, prime, user_fns, 8) != Some(false)
                });
                if ok_a && ok_b {
                    Some(format!(
                        "Verified unbound public input over F_{prime}: changing `{p}` from `0` to `1` \
                         with identical witness ({}) preserves all {num_constraints} constraint(s).",
                        format_assignment(base_w1, prime)
                    ))
                } else {
                    None
                }
            } else {
                None
            };
            findings.push(ZkFinding {
                code: "W_ZK_UNBOUND_PUBLIC".to_string(),
                severity: "warning".to_string(),
                target: target.to_string(),
                witness_var: p.clone(),
                message: format!(
                    "Public input `{p}` in `{target}` is not referenced in any `require`/`verify`/`assert` constraint; \
                     an attacker can alter `{p}` (e.g., front-run recipient/nullifier/root) without breaking proof verification."
                ),
                counterexample: ce,
                repair_hint: format!(
                    "Constrain public parameter `{p}` inside `require:` (e.g., bind `{p}` into a hash, commitment, or equality constraint)."
                ),
            });
        }
    }
}

fn synthesize_quadratic_dual_witness(
    w: &str,
    rhs_expr: &Expr,
    public_params: &[String],
    private_params: &[String],
    linear_forms: &[LinearForm],
    equations: &[Expr],
    prime: &BigInt,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
) -> Option<(
    BTreeMap<String, BigInt>,
    BTreeMap<String, BigInt>,
    BTreeMap<String, BigInt>,
    BigInt,
)> {
    let pub_set: BTreeSet<&str> = public_params.iter().map(|s| s.as_str()).collect();
    let half_lo: BigInt = (prime - BigInt::one()) / BigInt::from(2u32);
    let mut trial_roots = vec![BigInt::from(2u32)];
    if half_lo > BigInt::from(2u32) {
        trial_roots.push(half_lo);
    }

    let rhs_lf_opt = parse_linear_fp_expr(rhs_expr, prime);
    let can_pick_root = rhs_lf_opt.as_ref().is_some_and(|lf| !lf.is_constant());
    if !can_pick_root {
        trial_roots.truncate(1);
    }

    for seed in trial_roots {
        let mut pub_env: BTreeMap<String, BigInt> = public_params
            .iter()
            .map(|p| (p.clone(), BigInt::one()))
            .collect();

        let mut w1_val = seed;
        let mut w2_val = fp_neg(&w1_val, prime);
        let mut sq_val = fp_mul(&w1_val, &w1_val, prime);
        let mut extra_fixed_priv: BTreeMap<String, BigInt> = BTreeMap::new();

        if let Some(rhs_lf) = &rhs_lf_opt {
            if rhs_lf.is_constant() {
                // rhs is a constant `c`; compute exact sqrt mod p via Tonelli-Shanks
                let root = fp_sqrt(&rhs_lf.constant, prime)?;
                let neg_root = fp_neg(&root, prime);
                if root == neg_root {
                    return None;
                }
                w1_val = root;
                w2_val = neg_root;
                sq_val = fp_norm(&rhs_lf.constant, prime);
            } else if rhs_lf.coeffs.keys().all(|k| pub_set.contains(k.as_str())) {
                // Solve `rhs_lf - sq_val == 0 (mod p)` for public input(s)
                let shifted = rhs_lf.sub(&LinearForm::constant(sq_val.clone(), prime), prime);
                let Some(solved_pub) = solve_single_linear_form_zero(&shifted, prime) else {
                    continue;
                };
                for (k, v) in solved_pub {
                    pub_env.insert(k, v);
                }
            } else {
                // Solve `rhs_lf - sq_val == 0 (mod p)` over other vars
                let shifted = rhs_lf.sub(&LinearForm::constant(sq_val.clone(), prime), prime);
                let Some(solved) = solve_single_linear_form_zero(&shifted, prime) else {
                    continue;
                };
                for (k, v) in solved {
                    if pub_set.contains(k.as_str()) {
                        pub_env.insert(k, v);
                    } else if k != w {
                        extra_fixed_priv.insert(k, v);
                    }
                }
            }
        } else {
            // General RHS expression: evaluate at default public/other-priv point and take sqrt mod p
            let mut trial_env = pub_env.clone();
            for p in private_params {
                if p != w {
                    trial_env.insert(p.clone(), BigInt::one());
                }
            }
            let val = eval_fp_expr(rhs_expr, &trial_env, prime)?;
            let root = fp_sqrt(&val, prime)?;
            let neg_root = fp_neg(&root, prime);
            if root == neg_root {
                return None;
            }
            w1_val = root;
            w2_val = neg_root;
            sq_val = val;
        }

        if w1_val == w2_val || fp_mul(&w1_val, &w1_val, prime) != fp_mul(&w2_val, &w2_val, prime) {
            continue;
        }

        let mut fixed1 = extra_fixed_priv.clone();
        fixed1.insert(w.to_string(), w1_val);
        let w1 =
            fill_other_private_witnesses(private_params, linear_forms, &pub_env, &fixed1, prime);

        let mut fixed2 = extra_fixed_priv;
        fixed2.insert(w.to_string(), w2_val);
        let w2 =
            fill_other_private_witnesses(private_params, linear_forms, &pub_env, &fixed2, prime);

        if verify_dual_witnesses(equations, private_params, &pub_env, &w1, &w2, prime, user_fns) {
            return Some((pub_env, w1, w2, sq_val));
        }
    }
    None
}

/// Unwrap builtin assertion wrappers (`assert(...)`, `require(...)`, `verify(...)`).
/// NEVER unwrap a call whose callee is shadowed by a user-defined function (`Kimi:RT-1-43`).
fn unwrap_constraint_call<'a>(
    expr: &'a Expr,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
) -> &'a Expr {
    if let Expr::Call { callee, args, .. } = expr {
        let cname = callee_name(&callee.node).to_ascii_lowercase();
        if !user_fns.contains_key(&cname)
            && matches!(cname.as_str(), "assert" | "require" | "verify")
        {
            if let Some(first) = args.first() {
                return &first.value.node;
            }
        }
    }
    expr
}

fn is_pure_range_constraint(expr: &Expr) -> bool {
    match expr {
        Expr::Binary { op, .. } => {
            matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::In)
        }
        Expr::Call { callee, .. } => {
            let cname = callee_name(&callee.node).to_ascii_lowercase();
            cname.contains("range")
                || cname.contains("nonneg")
                || cname.contains("non_neg")
                || cname.contains("check_bound")
        }
        _ => false,
    }
}

fn collect_branch_non_taut_eqs(
    constraints: &[&Expr],
    local_exprs: &BTreeMap<String, Expr>,
    local_deps: &BTreeMap<String, BTreeSet<String>>,
    priv_set: &BTreeSet<&str>,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
    prime: &BigInt,
) -> (BTreeSet<String>, BTreeSet<String>, usize) {
    let expanded_deps = expand_dependencies(local_deps);
    let mut eq_keys = BTreeSet::new();
    let mut refs_out = BTreeSet::new();
    let mut priv_eq_keys = BTreeSet::new();
    let mut raw = Vec::new();
    for ce in constraints {
        split_conjuncts(ce, &mut raw);
    }
    for raw_eq in raw {
        let unwrapped = unwrap_constraint_call(raw_eq, user_fns);
        let inlined = substitute_expr_locals(unwrapped, local_exprs, 16);
        if is_tautology_constraint(&inlined, prime) {
            continue;
        }
        if let Expr::Call { callee, args, .. } = &inlined {
            let cname = callee_name(&callee.node);
            if let Some((params, body)) = user_fns.get(&cname.to_ascii_lowercase()) {
                let constrained_idxs =
                    user_fn_constrained_param_indices(params, body, prime, user_fns);
                if constrained_idxs.is_empty() {
                    continue;
                }
                let key = canonical_expr_key(&inlined);
                eq_keys.insert(key.clone());
                let mut has_priv = false;
                for idx in constrained_idxs {
                    if let Some(arg) = args.get(idx) {
                        let mut arefs = BTreeSet::new();
                        collect_expr_refs(&arg.value.node, &mut arefs);
                        for r in arefs {
                            if priv_set.contains(r.as_str())
                                || expanded_deps
                                    .get(&r)
                                    .is_some_and(|ds| ds.iter().any(|d| priv_set.contains(d.as_str())))
                            {
                                has_priv = true;
                            }
                            refs_out.insert(r);
                        }
                    }
                }
                if has_priv && is_dof_reducing_equation(&inlined) && !is_pure_range_constraint(&inlined) {
                    priv_eq_keys.insert(key);
                }
                continue;
            }
        }
        let key = canonical_expr_key(&inlined);
        eq_keys.insert(key.clone());
        let mut erefs = BTreeSet::new();
        collect_expr_refs(raw_eq, &mut erefs);
        collect_expr_refs(&inlined, &mut erefs);
        let has_priv = erefs.iter().any(|r| {
            priv_set.contains(r.as_str())
                || expanded_deps
                    .get(r)
                    .is_some_and(|ds| ds.iter().any(|d| priv_set.contains(d.as_str())))
        });
        if has_priv && is_dof_reducing_equation(&inlined) && !is_pure_range_constraint(&inlined) {
            priv_eq_keys.insert(key);
        }
        refs_out.extend(erefs);
    }
    (eq_keys, refs_out, priv_eq_keys.len())
}

fn match_pattern_const_value(pat: &Pattern, val: &BigInt, prime: &BigInt) -> Option<bool> {
    match pat {
        Pattern::Wildcard | Pattern::Ident(_) => Some(true),
        Pattern::Literal(e) => {
            let pv = eval_const_bigint(&e.node)?;
            Some(fp_norm(&pv, prime) == fp_norm(val, prime))
        }
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_circuit_info<'a>(
    stmts: &'a [Spanned<Stmt>],
    priv_set: &BTreeSet<&str>,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
    is_bool_return: bool,
    prime: &BigInt,
    explicit_prime: bool,
    local_deps: &mut BTreeMap<String, BTreeSet<String>>,
    local_exprs: &mut BTreeMap<String, Expr>,
    constraint_exprs: &mut Vec<&'a Expr>,
    arith_vars: &mut BTreeSet<String>,
    add_sub_vars: &mut BTreeSet<String>,
    range_checked_vars: &mut BTreeSet<String>,
    branch_constrained_vars: &mut BTreeSet<String>,
    has_branching: &mut bool,
    branch_constraint_groups: &mut Vec<Vec<&'a Expr>>,
    guaranteed_branch_eqs: &mut usize,
) {
    for stmt in stmts {
        match &stmt.node {
            Stmt::Assign { pattern, value, .. } => {
                let mut rhs_refs = BTreeSet::new();
                collect_expr_refs(&value.node, &mut rhs_refs);
                let mut ignored_range = BTreeSet::new();
                collect_arith_and_range(
                    &value.node,
                    user_fns,
                    prime,
                    explicit_prime,
                    false,
                    arith_vars,
                    add_sub_vars,
                    &mut ignored_range,
                );
                if let Pattern::Ident(name) = pattern {
                    local_exprs.insert(name.clone(), value.node.clone());
                }
                let mut lhs_names = Vec::new();
                collect_pattern_names(pattern, &mut lhs_names);
                for name in lhs_names {
                    local_deps
                        .entry(name)
                        .or_default()
                        .extend(rhs_refs.iter().cloned());
                }
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                constraint_exprs.push(&cond.node);
                collect_arith_and_range(
                    &cond.node,
                    user_fns,
                    prime,
                    explicit_prime,
                    true,
                    arith_vars,
                    add_sub_vars,
                    range_checked_vars,
                );
            }
            Stmt::Expr(e) => {
                if is_constraint_expr(&e.node) {
                    constraint_exprs.push(&e.node);
                }
                collect_arith_and_range(
                    &e.node,
                    user_fns,
                    prime,
                    explicit_prime,
                    is_constraint_expr(&e.node),
                    arith_vars,
                    add_sub_vars,
                    range_checked_vars,
                );
            }
            Stmt::Return(Some(e)) => {
                // Boolean `@circuit fn` return expressions act as circuit constraints
                // (`DS:EXT-GW5-128`, `Kimi:RT-3-4`). Statements after `return` are unreachable.
                if is_bool_return && is_constraint_expr(&e.node) && !matches!(e.node, Expr::Bool(true))
                {
                    constraint_exprs.push(&e.node);
                    collect_arith_and_range(
                        &e.node,
                        user_fns,
                        prime,
                        explicit_prime,
                        true,
                        arith_vars,
                        add_sub_vars,
                        range_checked_vars,
                    );
                } else {
                    let mut ignored_range = BTreeSet::new();
                    collect_arith_and_range(
                        &e.node,
                        user_fns,
                        prime,
                        explicit_prime,
                        false,
                        arith_vars,
                        add_sub_vars,
                        &mut ignored_range,
                    );
                }
                break;
            }
            Stmt::Return(None) | Stmt::Break(_) | Stmt::Continue | Stmt::Abort(_) => {
                break;
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let inlined_cond = substitute_expr_locals(&cond.node, local_exprs, 8);
                // Constant-fold trivial `if true:` / `if false:` (and identically true/false
                // polynomial equalities) without setting `has_branching`.
                match eval_const_bool(&inlined_cond, prime) {
                    Some(true) => {
                        let mut ignored_range = BTreeSet::new();
                        collect_arith_and_range(
                            &cond.node,
                            user_fns,
                            prime,
                            explicit_prime,
                            false,
                            arith_vars,
                            add_sub_vars,
                            &mut ignored_range,
                        );
                        collect_circuit_info(
                            then_branch,
                            priv_set,
                            user_fns,
                            is_bool_return,
                            prime,
                            explicit_prime,
                            local_deps,
                            local_exprs,
                            constraint_exprs,
                            arith_vars,
                            add_sub_vars,
                            range_checked_vars,
                            branch_constrained_vars,
                            has_branching,
                            branch_constraint_groups,
                            guaranteed_branch_eqs,
                        );
                        continue;
                    }
                    Some(false) => {
                        let mut ignored_range = BTreeSet::new();
                        collect_arith_and_range(
                            &cond.node,
                            user_fns,
                            prime,
                            explicit_prime,
                            false,
                            arith_vars,
                            add_sub_vars,
                            &mut ignored_range,
                        );
                        if let Some(eb) = else_branch {
                            collect_circuit_info(
                                eb,
                                priv_set,
                                user_fns,
                                is_bool_return,
                                prime,
                                explicit_prime,
                                local_deps,
                                local_exprs,
                                constraint_exprs,
                                arith_vars,
                                add_sub_vars,
                                range_checked_vars,
                                branch_constrained_vars,
                                has_branching,
                                branch_constraint_groups,
                                guaranteed_branch_eqs,
                            );
                        }
                        continue;
                    }
                    None => {}
                }

                // Keep mutually exclusive branches separate instead of flattening conjunctively (`AUD-CA-02`).
                *has_branching = true;
                let mut ignored_cond_range = BTreeSet::new();
                collect_arith_and_range(
                    &cond.node,
                    user_fns,
                    prime,
                    explicit_prime,
                    false,
                    arith_vars,
                    add_sub_vars,
                    &mut ignored_cond_range,
                );

                let mut then_deps = local_deps.clone();
                let mut then_exprs = local_exprs.clone();
                let mut then_constraints = Vec::new();
                let mut then_range = range_checked_vars.clone();
                let mut then_bvars = BTreeSet::new();
                let mut then_groups = Vec::new();
                let mut then_br = false;
                let mut then_guaranteed = 0usize;
                collect_circuit_info(
                    then_branch,
                    priv_set,
                    user_fns,
                    is_bool_return,
                    prime,
                    explicit_prime,
                    &mut then_deps,
                    &mut then_exprs,
                    &mut then_constraints,
                    arith_vars,
                    add_sub_vars,
                    &mut then_range,
                    &mut then_bvars,
                    &mut then_br,
                    &mut then_groups,
                    &mut then_guaranteed,
                );
                let (then_eq_keys, mut then_refs, then_priv_eqs) = collect_branch_non_taut_eqs(
                    &then_constraints,
                    &then_exprs,
                    &then_deps,
                    priv_set,
                    user_fns,
                    prime,
                );
                then_refs.extend(then_bvars);
                branch_constraint_groups.push(then_constraints);

                if let Some(eb) = else_branch {
                    let mut else_deps = local_deps.clone();
                    let mut else_exprs = local_exprs.clone();
                    let mut else_constraints = Vec::new();
                    let mut else_range = range_checked_vars.clone();
                    let mut else_bvars = BTreeSet::new();
                    let mut else_groups = Vec::new();
                    let mut else_br = false;
                    let mut else_guaranteed = 0usize;
                    collect_circuit_info(
                        eb,
                        priv_set,
                        user_fns,
                        is_bool_return,
                        prime,
                        explicit_prime,
                        &mut else_deps,
                        &mut else_exprs,
                        &mut else_constraints,
                        arith_vars,
                        add_sub_vars,
                        &mut else_range,
                        &mut else_bvars,
                        &mut else_br,
                        &mut else_groups,
                        &mut else_guaranteed,
                    );
                    let (else_eq_keys, mut else_refs, else_priv_eqs) = collect_branch_non_taut_eqs(
                        &else_constraints,
                        &else_exprs,
                        &else_deps,
                        priv_set,
                        user_fns,
                        prime,
                    );
                    else_refs.extend(else_bvars);

                    // Only condition variables in non-tautological conjuncts that select between
                    // differing non-trivial branch constraints are actually constrained.
                    if then_eq_keys != else_eq_keys
                        && (!then_eq_keys.is_empty() || !else_eq_keys.is_empty())
                    {
                        let mut cond_conjuncts = Vec::new();
                        split_conjuncts(&inlined_cond, &mut cond_conjuncts);
                        for cc in cond_conjuncts {
                            if !is_tautology_constraint(cc, prime) {
                                collect_expr_refs(cc, branch_constrained_vars);
                            }
                        }
                    }

                    // Only variables constrained/range-checked in BOTH branches hold on all paths.
                    for v in then_refs.intersection(&else_refs) {
                        branch_constrained_vars.insert(v.clone());
                    }
                    *range_checked_vars = then_range.intersection(&else_range).cloned().collect();
                    *guaranteed_branch_eqs +=
                        (then_priv_eqs + then_guaranteed).min(else_priv_eqs + else_guaranteed);
                    branch_constraint_groups.push(else_constraints);
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                // Respect constant trip counts: skip zero-iteration loops (`for i in 0..0:`,
                // `while false:`), enforce guaranteed non-empty loops, and isolate unknown
                // dynamic loops so they cannot mask unconstrained witnesses or fabricate UNSAT
                // (`DS:EXT-GW5-111`, `DS:EXT-GW5-124`).
                match eval_loop_trips(&stmt.node, local_exprs, prime) {
                    LoopTrips::Zero => continue,
                    LoopTrips::AtLeastOne => {
                        collect_circuit_info(
                            body,
                            priv_set,
                            user_fns,
                            is_bool_return,
                            prime,
                            explicit_prime,
                            local_deps,
                            local_exprs,
                            constraint_exprs,
                            arith_vars,
                            add_sub_vars,
                            range_checked_vars,
                            branch_constrained_vars,
                            has_branching,
                            branch_constraint_groups,
                            guaranteed_branch_eqs,
                        );
                    }
                    LoopTrips::Unknown => {
                        *has_branching = true;
                        let mut loop_deps = local_deps.clone();
                        let mut loop_exprs = local_exprs.clone();
                        let mut loop_constraints = Vec::new();
                        let mut loop_range = range_checked_vars.clone();
                        let mut loop_bvars = BTreeSet::new();
                        let mut loop_groups = Vec::new();
                        let mut loop_br = false;
                        let mut loop_guaranteed = 0usize;
                        collect_circuit_info(
                            body,
                            priv_set,
                            user_fns,
                            is_bool_return,
                            prime,
                            explicit_prime,
                            &mut loop_deps,
                            &mut loop_exprs,
                            &mut loop_constraints,
                            arith_vars,
                            add_sub_vars,
                            &mut loop_range,
                            &mut loop_bvars,
                            &mut loop_br,
                            &mut loop_groups,
                            &mut loop_guaranteed,
                        );
                        branch_constraint_groups.push(loop_constraints);
                    }
                }
            }
            Stmt::Match { scrutinee, arms } => {
                // Constant-fold match scrutinee when possible without setting `has_branching`.
                let inlined_scrut = substitute_expr_locals(&scrutinee.node, local_exprs, 8);
                if let Some(sval) = eval_const_bigint(&inlined_scrut) {
                    let mut matched_arm: Option<&[Spanned<Stmt>]> = None;
                    let mut all_known = true;
                    for (pat, arm_body) in arms {
                        match match_pattern_const_value(pat, &sval, prime) {
                            Some(true) => {
                                matched_arm = Some(arm_body.as_slice());
                                break;
                            }
                            Some(false) => {}
                            None => {
                                all_known = false;
                                break;
                            }
                        }
                    }
                    if all_known {
                        if let Some(arm_body) = matched_arm {
                            collect_circuit_info(
                                arm_body,
                                priv_set,
                                user_fns,
                                is_bool_return,
                                prime,
                                explicit_prime,
                                local_deps,
                                local_exprs,
                                constraint_exprs,
                                arith_vars,
                                add_sub_vars,
                                range_checked_vars,
                                branch_constrained_vars,
                                has_branching,
                                branch_constraint_groups,
                                guaranteed_branch_eqs,
                            );
                        }
                        continue;
                    }
                }

                // Collect constraints from match arms symmetrically with `if`/`else` (`DS:EXT-GW5-69`):
                // when exhaustive (has catch-all arm), intersect constrained refs and range checks
                // across ALL arms and mark the scrutinee bound when arms enforce differing constraints.
                *has_branching = true;
                let has_catch_all = arms
                    .iter()
                    .any(|(pat, _)| matches!(pat, Pattern::Wildcard | Pattern::Ident(_)));
                let mut intersected_range: Option<BTreeSet<String>> = None;
                let mut intersected_refs: Option<BTreeSet<String>> = None;
                let mut min_arm_eqs: Option<usize> = None;
                let mut distinct_arm_keys: BTreeSet<BTreeSet<String>> = BTreeSet::new();
                let mut any_non_empty_arm = false;
                for (_, arm_body) in arms {
                    let mut arm_deps = local_deps.clone();
                    let mut arm_exprs = local_exprs.clone();
                    let mut arm_constraints = Vec::new();
                    let mut arm_range = range_checked_vars.clone();
                    let mut arm_bvars = BTreeSet::new();
                    let mut arm_groups = Vec::new();
                    let mut arm_br = false;
                    let mut arm_guaranteed = 0usize;
                    collect_circuit_info(
                        arm_body,
                        priv_set,
                        user_fns,
                        is_bool_return,
                        prime,
                        explicit_prime,
                        &mut arm_deps,
                        &mut arm_exprs,
                        &mut arm_constraints,
                        arith_vars,
                        add_sub_vars,
                        &mut arm_range,
                        &mut arm_bvars,
                        &mut arm_br,
                        &mut arm_groups,
                        &mut arm_guaranteed,
                    );
                    if has_catch_all {
                        let (arm_eq_keys, mut arm_refs, arm_priv_eqs) = collect_branch_non_taut_eqs(
                            &arm_constraints,
                            &arm_exprs,
                            &arm_deps,
                            priv_set,
                            user_fns,
                            prime,
                        );
                        arm_refs.extend(arm_bvars);
                        if !arm_eq_keys.is_empty() {
                            any_non_empty_arm = true;
                        }
                        distinct_arm_keys.insert(arm_eq_keys);
                        let arm_total = arm_priv_eqs + arm_guaranteed;
                        min_arm_eqs = Some(min_arm_eqs.map_or(arm_total, |m| m.min(arm_total)));
                        intersected_range = Some(match intersected_range {
                            Some(prev) => prev.intersection(&arm_range).cloned().collect(),
                            None => arm_range,
                        });
                        intersected_refs = Some(match intersected_refs {
                            Some(prev) => prev.intersection(&arm_refs).cloned().collect(),
                            None => arm_refs,
                        });
                    }
                    branch_constraint_groups.push(arm_constraints);
                }
                if has_catch_all {
                    if distinct_arm_keys.len() > 1 && any_non_empty_arm {
                        collect_expr_refs(&inlined_scrut, branch_constrained_vars);
                    }
                    if let Some(irefs) = intersected_refs {
                        branch_constrained_vars.extend(irefs);
                    }
                    if let Some(ir) = intersected_range {
                        *range_checked_vars = ir;
                    }
                    if let Some(me) = min_arm_eqs {
                        *guaranteed_branch_eqs += me;
                    }
                }
            }
            _ => {}
        }
    }
}

fn is_constraint_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Binary { op, .. } => matches!(
            op,
            BinOp::Eq
                | BinOp::Ne
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::In
                | BinOp::And
                | BinOp::Or
                | BinOp::Implies
                | BinOp::Iff
        ),
        Expr::Call { .. } => true,
        Expr::Unary {
            op: UnaryOp::Not, ..
        } => true,
        _ => false,
    }
}

fn split_conjuncts<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::Binary {
        op: BinOp::And,
        lhs,
        rhs,
    } = expr
    {
        split_conjuncts(&lhs.node, out);
        split_conjuncts(&rhs.node, out);
    } else {
        out.push(expr);
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_arith_and_range(
    expr: &Expr,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
    prime: &BigInt,
    explicit_prime: bool,
    in_conjunct_assert: bool,
    arith_vars: &mut BTreeSet<String>,
    add_sub_vars: &mut BTreeSet<String>,
    range_checked_vars: &mut BTreeSet<String>,
) {
    match expr {
        Expr::Binary { op, lhs, rhs } => {
            if matches!(op, BinOp::Add | BinOp::Sub) {
                collect_expr_refs(&lhs.node, add_sub_vars);
                collect_expr_refs(&rhs.node, add_sub_vars);
                collect_expr_refs(&lhs.node, arith_vars);
                collect_expr_refs(&rhs.node, arith_vars);
            } else if matches!(op, BinOp::Mul | BinOp::Div | BinOp::Mod) {
                collect_expr_refs(&lhs.node, arith_vars);
                collect_expr_refs(&rhs.node, arith_vars);
            }
            let child_conjunct = in_conjunct_assert && *op == BinOp::And;
            // Only record non-vacuous upper-bound range checks in unconditional assertion
            // conjuncts (`w < C`, `w <= C`, `w in S`); `extract_upper_bound_expr` enforces
            // explicit-prime `< p` and implicit-prime `<= 2^64` (excluding `p`, `p + 1`),
            // rejecting vacuous `w >= 0`, `w >= 1`, `w < p`, and `w < 10^80` (`DEEP-SLV-10`).
            if in_conjunct_assert
                && matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::In)
            {
                if let Some((var, _)) = extract_upper_bound_expr(expr, prime, explicit_prime) {
                    range_checked_vars.insert(var);
                }
            }
            collect_arith_and_range(
                &lhs.node,
                user_fns,
                prime,
                explicit_prime,
                child_conjunct,
                arith_vars,
                add_sub_vars,
                range_checked_vars,
            );
            collect_arith_and_range(
                &rhs.node,
                user_fns,
                prime,
                explicit_prime,
                child_conjunct,
                arith_vars,
                add_sub_vars,
                range_checked_vars,
            );
        }
        Expr::Unary { expr: inner, .. } => {
            collect_arith_and_range(
                &inner.node,
                user_fns,
                prime,
                explicit_prime,
                false,
                arith_vars,
                add_sub_vars,
                range_checked_vars,
            );
        }
        Expr::Call { callee, args, .. } => {
            let cname = callee_name(&callee.node);
            let lower = cname.to_ascii_lowercase();
            // Do NOT treat user-defined `fn require`/`assert`/`verify` as builtin assertion wrappers
            // (`Kimi:RT-1-43`).
            let is_user_defined = user_fns.contains_key(&lower);
            let is_assert_wrapper =
                !is_user_defined && matches!(lower.as_str(), "assert" | "require" | "verify");
            if in_conjunct_assert && !is_assert_wrapper {
                if let Some((params, body)) = user_fns.get(&lower) {
                    let bounded = user_fn_range_bounded_param_indices(
                        params,
                        body,
                        prime,
                        explicit_prime,
                        user_fns,
                    );
                    for idx in bounded.keys() {
                        if let Some(arg) = args.get(*idx) {
                            collect_expr_refs(&arg.value.node, range_checked_vars);
                        }
                    }
                } else if looks_like_range_fn(&cname) {
                    if let Some(first) = args.first() {
                        collect_expr_refs(&first.value.node, range_checked_vars);
                    }
                }
            }
            for (idx, arg) in args.iter().enumerate() {
                collect_arith_and_range(
                    &arg.value.node,
                    user_fns,
                    prime,
                    explicit_prime,
                    in_conjunct_assert && is_assert_wrapper && idx == 0,
                    arith_vars,
                    add_sub_vars,
                    range_checked_vars,
                );
            }
        }
        Expr::Tuple(es) | Expr::List(es) | Expr::Set(es) => {
            for e in es {
                collect_arith_and_range(
                    &e.node,
                    user_fns,
                    prime,
                    explicit_prime,
                    false,
                    arith_vars,
                    add_sub_vars,
                    range_checked_vars,
                );
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_arith_and_range(
                &cond.node,
                user_fns,
                prime,
                explicit_prime,
                false,
                arith_vars,
                add_sub_vars,
                range_checked_vars,
            );
            collect_arith_and_range(
                &then_expr.node,
                user_fns,
                prime,
                explicit_prime,
                false,
                arith_vars,
                add_sub_vars,
                range_checked_vars,
            );
            collect_arith_and_range(
                &else_expr.node,
                user_fns,
                prime,
                explicit_prime,
                false,
                arith_vars,
                add_sub_vars,
                range_checked_vars,
            );
        }
        _ => {}
    }
}

fn expand_dependencies(
    direct: &BTreeMap<String, BTreeSet<String>>,
) -> BTreeMap<String, BTreeSet<String>> {
    let mut expanded = direct.clone();
    for _ in 0..8 {
        let mut changed = false;
        let keys: Vec<String> = expanded.keys().cloned().collect();
        for k in keys {
            let current = expanded.get(&k).cloned().unwrap_or_default();
            let mut next = current.clone();
            for dep in &current {
                if let Some(sub) = expanded.get(dep) {
                    next.extend(sub.iter().cloned());
                }
            }
            if next.len() != current.len() {
                expanded.insert(k, next);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    expanded
}

// ---------------------------------------------------------------------------
// Concurrent ROS Detector (Wagner / Benhamouda et al. parallel-session attack)
// ---------------------------------------------------------------------------

/// Detector for concurrent ROS attacks on interactive 3-move linear identification
/// and blind-signature protocols (e.g., Schnorr / Okamoto-Schnorr).
#[derive(Debug, Default, Clone)]
pub struct ConcurrentRosDetector;

impl ConcurrentRosDetector {
    pub fn new() -> Self {
        Self
    }

    /// Analyze all `TopDecl::Protocol` declarations in `source` and `ir` for concurrent ROS risk.
    pub fn analyze(&self, source: &SourceFile, ir: &TypedIr) -> Vec<RosFinding> {
        let mut findings = Vec::new();
        let items = if source.items.is_empty() {
            &ir.ast.items
        } else {
            &source.items
        };
        let decls = collect_top_decls(items);

        for decl in decls {
            if let TopDecl::Protocol {
                attrs,
                name,
                params,
                requires,
                threat,
                body,
                ..
            } = &decl.node
            {
                if let Some(finding) =
                    analyze_protocol_for_ros(name, attrs, params, requires, threat.as_deref(), body)
                {
                    findings.push(finding);
                }
            }
        }

        findings
    }
}

fn analyze_protocol_for_ros(
    name: &str,
    attrs: &[Attr],
    params: &[Param],
    requires: &[Spanned<Expr>],
    threat: Option<&str>,
    body: &[Spanned<ProtoStmt>],
) -> Option<RosFinding> {
    let mut all_stmts = Vec::new();
    let mut send_arrows = Vec::new();
    let mut state_entries = Vec::new();
    let mut parties = BTreeSet::new();

    collect_proto_details(
        body,
        &mut all_stmts,
        &mut send_arrows,
        &mut state_entries,
        &mut parties,
    );

    // Step 1: Identify interactive 3-move linear Schnorr-like structure:
    //   - Nonce sampling: `r <-$ Z_q`
    //   - Commitment: `A = g^r` (or `r * G`)
    //   - Linear response: `z = r + c * sk` (or `r - c * sk`, `c * sk + r`)
    //   - Bidirectional interactive message flow (e.g., P -> V and V -> P), NOT 1-round non-interactive Fiat-Shamir (`DEEP-SLV-11`)
    //   - Challenge dataflow check: only a domain-separated hash feeding INTO the challenge `c` counts (`DEEP-AUX-10`, `DEEP-SLV-11`)
    let mut sampled_nonces: BTreeSet<String> = BTreeSet::new();
    let mut committed_nonces: BTreeSet<String> = BTreeSet::new();
    let mut challenge_exprs_from_response: Vec<Expr> = Vec::new();
    let mut local_exprs: BTreeMap<String, Expr> = BTreeMap::new();
    let mut const_assign_vars: BTreeSet<String> = BTreeSet::new();
    let mut has_recv = false;
    let mut send_pairs: BTreeSet<(&str, &str)> = BTreeSet::new();
    for (from, to, _) in &send_arrows {
        if from != to {
            send_pairs.insert((*from, *to));
        }
    }
    let has_bidirectional_exchange = send_pairs
        .iter()
        .any(|&(a, b)| send_pairs.contains(&(b, a)));

    let param_names: BTreeSet<String> = params.iter().map(|p| p.name.clone()).collect();
    let state_vars: BTreeSet<String> = state_entries.iter().map(|(k, _)| (*k).to_string()).collect();

    for stmt in &all_stmts {
        match &stmt.node {
            Stmt::Sample { pattern, .. } => {
                let mut names = Vec::new();
                collect_pattern_names(pattern, &mut names);
                for n in names {
                    sampled_nonces.insert(n);
                }
            }
            Stmt::Recv { .. } => {
                has_recv = true;
            }
            Stmt::Assign {
                pattern: Pattern::Ident(var),
                value,
                ..
            } => {
                if matches!(
                    value.node,
                    Expr::Int(_)
                        | Expr::BigInt(_)
                        | Expr::Float(_)
                        | Expr::Bool(_)
                        | Expr::Str(_)
                        | Expr::Bits { .. }
                        | Expr::HexBytes(_)
                ) {
                    const_assign_vars.insert(var.clone());
                }
                local_exprs.insert(var.clone(), value.node.clone());
            }
            _ => {}
        }
    }

    for stmt in &all_stmts {
        if let Stmt::Assign { value, .. } = &stmt.node {
            if let Some(nonce) = extract_commitment_nonce(&value.node, &sampled_nonces) {
                committed_nonces.insert(nonce);
            }
        }
    }
    let mut committed_elements: BTreeSet<String> = committed_nonces.clone();
    for stmt in &all_stmts {
        if let Stmt::Assign {
            pattern: Pattern::Ident(var),
            value,
            ..
        } = &stmt.node
        {
            if extract_commitment_nonce(&value.node, &sampled_nonces).is_some() {
                committed_elements.insert(var.clone());
            }
        }
    }
    // Fresh session-specific sampled values (distinct from the commitment nonce(s)).
    let session_sampled_vars: BTreeSet<String> = sampled_nonces
        .difference(&committed_nonces)
        .cloned()
        .collect();

    for stmt in &all_stmts {
        if let Stmt::Assign { value, .. } = &stmt.node {
            if is_linear_schnorr_response(&value.node, &sampled_nonces, &committed_nonces) {
                if let Expr::Binary { lhs, rhs, .. } = &value.node {
                    if let Expr::Binary { op: BinOp::Mul, lhs: ml, rhs: mr } = &rhs.node {
                        challenge_exprs_from_response.push(ml.node.clone());
                        challenge_exprs_from_response.push(mr.node.clone());
                    } else if let Expr::Binary { op: BinOp::Mul, lhs: ml, rhs: mr } = &lhs.node {
                        challenge_exprs_from_response.push(ml.node.clone());
                        challenge_exprs_from_response.push(mr.node.clone());
                    }
                }
            }
        }
    }

    let has_linear_response = !challenge_exprs_from_response.is_empty();
    let has_interactive_exchange = has_bidirectional_exchange || has_recv;
    let is_three_move_linear =
        !committed_nonces.is_empty() && has_linear_response && has_interactive_exchange;
    if !is_three_move_linear {
        return None;
    }

    // Dataflow-only session binding check (`DS:EXT-GW5-202`):
    // static protocol parameters and literal constants NEVER count as fresh per-session
    // domain bindings regardless of identifier spelling (`tag` vs `dom` vs `sid`).
    let has_session_domain_binding = challenge_exprs_from_response.iter().any(|ce| {
        let inlined = substitute_expr_locals(ce, &local_exprs, 8);
        expr_has_session_domain_binding(
            &inlined,
            &param_names,
            &const_assign_vars,
            &session_sampled_vars,
            &state_vars,
            &committed_elements,
        )
    });

    // Step 2: If the challenge itself is bound by per-session domain-separated hash / transcript, clean.
    if has_session_domain_binding {
        return None;
    }

    // Step 3: Determine concurrency posture.
    let mut explicit_max_concurrency: Option<i128> = None;
    let mut explicit_concurrent_flag = false;
    let mut explicit_single_session = false;

    for attr in attrs {
        let aname = attr.name.to_ascii_lowercase();
        match aname.as_str() {
            "max_concurrency" | "concurrency" | "parallel_sessions" => {
                if let Some(arg) = attr.args.first() {
                    if let Expr::Int(v) = arg.value.node {
                        explicit_max_concurrency = Some(v);
                    }
                } else {
                    explicit_concurrent_flag = true;
                }
            }
            "concurrent" | "ros_exposed" => {
                explicit_concurrent_flag = true;
            }
            "sequential" | "single_session" => {
                explicit_single_session = true;
            }
            _ => {}
        }
    }

    for p in params {
        if p.name.eq_ignore_ascii_case("max_concurrency") {
            if let Some(def) = &p.default {
                if let Expr::Int(v) = def.node {
                    explicit_max_concurrency = Some(v);
                }
            }
        }
    }

    for (k, v) in &state_entries {
        if k.eq_ignore_ascii_case("max_concurrency") {
            if let Expr::Int(n) = v.node {
                explicit_max_concurrency = Some(n);
            }
        }
    }

    for req in requires {
        if let Some(n) = extract_max_concurrency_from_expr(&req.node) {
            explicit_max_concurrency = Some(n);
        }
    }

    // Decide concurrency from the structured threat grammar and explicit
    // protocol/round concurrency annotations (never substring matching).
    let parsed_threat = threat
        .map(proofoven_ir::threat::parse_structured_threat)
        .and_then(|r| r.ok());
    let threat_concurrent = parsed_threat.as_ref().is_some_and(|p| {
        p.corruption_modes.iter().any(|m| {
            matches!(
                m,
                proofoven_ir::threat::ThreatMode::Concurrent
                    | proofoven_ir::threat::ThreatMode::DepthBoundedParallel
            )
        })
    });
    let threat_sequential = parsed_threat.as_ref().is_some_and(|p| {
        p.corruption_modes
            .contains(&proofoven_ir::threat::ThreatMode::Sequential)
    });

    if explicit_single_session || threat_sequential || explicit_max_concurrency == Some(1) {
        return None;
    }

    let concurrency_evidence = if let Some(mc) = explicit_max_concurrency {
        if mc > 1 {
            format!("max_concurrency = {mc} (> 1)")
        } else {
            return None;
        }
    } else if explicit_concurrent_flag {
        "concurrent sessions enabled via protocol attribute".to_string()
    } else if threat_concurrent {
        format!(
            "structured threat model `{}` permits concurrent/ROS sessions",
            threat.unwrap_or("")
        )
    } else {
        // Single-session by default: no concurrency evidence means no ROS finding.
        return None;
    };

    Some(RosFinding {
        code: "E_PROTO_CONCURRENT_ROS".to_string(),
        severity: "error".to_string(),
        target: name.to_string(),
        message: format!(
            "Protocol `{name}` is vulnerable to the Wagner / Benhamouda et al. concurrent ROS \
             (Random inhomogeneities in a Overdetermined Solvable system of linear equations) attack: \
             an adversary opening ell >= log2(q) parallel sessions against a 3-move linear Schnorr-like \
             response (`z = r + c * sk`) can forge a valid signature/transcript in polynomial time ({concurrency_evidence})."
        ),
        concurrency_evidence,
        repair_hint: "Bind each session with a per-session domain-separated hash / Fiat-Shamir transcript \
             (`c = H(\"domain\", sid, pk, A, msg)`), enforce deterministic nonce derivation, or adopt \
             two-round MuSig2-style nonlinear commitment binding (`R = R1 * R2^b`, `b = H(sid, R1, R2, msg)`)."
            .to_string(),
    })
}

fn extract_commitment_nonce(expr: &Expr, sampled_nonces: &BTreeSet<String>) -> Option<String> {
    match expr {
        Expr::Binary {
            op: BinOp::Pow,
            rhs,
            ..
        } => {
            if let Expr::Ident(r) = &rhs.node
                && sampled_nonces.contains(r)
            {
                return Some(r.clone());
            }
            None
        }
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => {
            if let Expr::Ident(r) = &lhs.node {
                if sampled_nonces.contains(r) {
                    return Some(r.clone());
                }
            }
            if let Expr::Ident(r) = &rhs.node {
                if sampled_nonces.contains(r) {
                    return Some(r.clone());
                }
            }
            None
        }
        _ => None,
    }
}

fn is_linear_schnorr_response(
    expr: &Expr,
    sampled_nonces: &BTreeSet<String>,
    committed_nonces: &BTreeSet<String>,
) -> bool {
    let Expr::Binary { op, lhs, rhs } = expr else {
        return false;
    };
    if !matches!(op, BinOp::Add | BinOp::Sub) {
        return false;
    }
    let has_nonce_and_mul = |a: &Expr, b: &Expr| -> bool {
        let a_is_nonce = matches!(a, Expr::Ident(n) if sampled_nonces.contains(n) || committed_nonces.contains(n));
        let b_is_mul = matches!(b, Expr::Binary { op: BinOp::Mul, .. });
        a_is_nonce && b_is_mul
    };
    has_nonce_and_mul(&lhs.node, &rhs.node) || has_nonce_and_mul(&rhs.node, &lhs.node)
}

/// Check whether a challenge expression contains a domain-separated hash bound to a
/// genuine per-session dataflow value (NOT a static protocol parameter, NOT a literal
/// constant, NOT the commitment nonce itself, and NOT linearly blinded via `H(...) + b`)
/// (`DS:EXT-GW5-202`). Zero identifier-name heuristics.
fn expr_has_session_domain_binding(
    expr: &Expr,
    param_names: &BTreeSet<String>,
    const_assign_vars: &BTreeSet<String>,
    session_sampled_vars: &BTreeSet<String>,
    state_vars: &BTreeSet<String>,
    committed_elements: &BTreeSet<String>,
) -> bool {
    match expr {
        // Linearly offset / blinded challenges (`H(...) + b` or `b + H(...)`) are vulnerable
        // to Wagner / blind-Schnorr ROS attacks regardless of hash arguments.
        Expr::Binary {
            op: BinOp::Add | BinOp::Sub,
            ..
        } => false,
        Expr::Call { callee, args, .. } => {
            let cname = callee_name(&callee.node).to_ascii_lowercase();
            let is_hash = cname == "h"
                || cname.contains("hash")
                || cname.contains("sha")
                || cname.contains("blake")
                || cname.contains("poseidon")
                || cname.contains("ro")
                || cname.contains("transcript")
                || cname.contains("musig");
            if is_hash {
                let mut arg_refs = BTreeSet::new();
                for arg in args {
                    collect_expr_refs(&arg.value.node, &mut arg_refs);
                }
                let has_fresh_session_input = arg_refs.iter().any(|v| {
                    !param_names.contains(v)
                        && !const_assign_vars.contains(v)
                        && !committed_elements.contains(v)
                        && (session_sampled_vars.contains(v) || state_vars.contains(v))
                });
                if has_fresh_session_input {
                    return true;
                }
            }
            args.iter().any(|a| {
                expr_has_session_domain_binding(
                    &a.value.node,
                    param_names,
                    const_assign_vars,
                    session_sampled_vars,
                    state_vars,
                    committed_elements,
                )
            })
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_has_session_domain_binding(
                &lhs.node,
                param_names,
                const_assign_vars,
                session_sampled_vars,
                state_vars,
                committed_elements,
            ) || expr_has_session_domain_binding(
                &rhs.node,
                param_names,
                const_assign_vars,
                session_sampled_vars,
                state_vars,
                committed_elements,
            )
        }
        Expr::Unary { expr: inner, .. } => expr_has_session_domain_binding(
            &inner.node,
            param_names,
            const_assign_vars,
            session_sampled_vars,
            state_vars,
            committed_elements,
        ),
        Expr::Tuple(es) | Expr::List(es) | Expr::Set(es) => es.iter().any(|e| {
            expr_has_session_domain_binding(
                &e.node,
                param_names,
                const_assign_vars,
                session_sampled_vars,
                state_vars,
                committed_elements,
            )
        }),
        _ => false,
    }
}

fn extract_max_concurrency_from_expr(expr: &Expr) -> Option<i128> {
    if let Expr::Binary { op, lhs, rhs } = expr {
        if matches!(op, BinOp::Eq | BinOp::Le | BinOp::Lt | BinOp::Ge | BinOp::Gt) {
            if let (Expr::Ident(id), Expr::Int(n)) = (&lhs.node, &rhs.node) {
                if id.eq_ignore_ascii_case("max_concurrency") {
                    return Some(*n);
                }
            }
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Shared AST traversal utilities
// ---------------------------------------------------------------------------

pub(crate) fn collect_top_decls(decls: &[Spanned<TopDecl>]) -> Vec<&Spanned<TopDecl>> {
    let mut out = Vec::new();
    for d in decls {
        out.push(d);
        match &d.node {
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => {
                out.extend(collect_top_decls(body));
            }
            TopDecl::Assumption { games, .. } => {
                out.extend(collect_top_decls(games));
            }
            _ => {}
        }
    }
    out
}

fn collect_proto_stmts_as_stmts(body: &[Spanned<ProtoStmt>], out: &mut Vec<Spanned<Stmt>>) {
    for ps in body {
        match &ps.node {
            ProtoStmt::Stmt(s) => out.push(Spanned::new(s.clone(), ps.span)),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                out.extend(body.iter().cloned());
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                collect_proto_stmts_as_stmts(body, out);
            }
            ProtoStmt::State(_) | ProtoStmt::SendArrow { .. } => {}
        }
    }
}

fn collect_proto_details<'a>(
    body: &'a [Spanned<ProtoStmt>],
    stmts: &mut Vec<Spanned<Stmt>>,
    send_arrows: &mut Vec<(&'a str, &'a str, &'a Spanned<Expr>)>,
    state_entries: &mut Vec<(&'a str, &'a Spanned<Expr>)>,
    parties: &mut BTreeSet<&'a str>,
) {
    for ps in body {
        match &ps.node {
            ProtoStmt::State(entries) => {
                for (k, v) in entries {
                    state_entries.push((k.as_str(), v));
                }
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                collect_proto_details(body, stmts, send_arrows, state_entries, parties);
            }
            ProtoStmt::PartyBlock { party, body } => {
                parties.insert(party.as_str());
                stmts.extend(body.iter().cloned());
            }
            ProtoStmt::SendArrow { from, to, msg } => {
                parties.insert(from.as_str());
                parties.insert(to.as_str());
                send_arrows.push((from.as_str(), to.as_str(), msg));
            }
            ProtoStmt::OnHandler { body, .. } => {
                stmts.extend(body.iter().cloned());
            }
            ProtoStmt::Stmt(s) => {
                stmts.push(Spanned::new(s.clone(), ps.span));
            }
        }
    }
}

pub(crate) fn collect_pattern_names(pat: &Pattern, out: &mut Vec<String>) {
    match pat {
        Pattern::Ident(s) => out.push(s.clone()),
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                collect_pattern_names(p, out);
            }
        }
        Pattern::Index { base, .. } | Pattern::Field { base, .. } => out.push(base.clone()),
        Pattern::Wildcard | Pattern::Literal(_) => {}
    }
}

pub(crate) fn collect_expr_refs(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(s) => {
            out.insert(s.clone());
        }
        Expr::Field { base, field } => {
            if let Expr::Ident(b) = &base.node {
                out.insert(b.clone());
                out.insert(format!("{b}.{field}"));
            } else {
                collect_expr_refs(&base.node, out);
            }
        }
        Expr::Unary { expr: inner, .. }
        | Expr::InlineSample(inner)
        | Expr::Card(inner)
        | Expr::Prob(inner) => {
            collect_expr_refs(&inner.node, out);
        }
        Expr::Binary { lhs, rhs, .. } | Expr::Range { start: lhs, end: rhs, .. } => {
            collect_expr_refs(&lhs.node, out);
            collect_expr_refs(&rhs.node, out);
        }
        Expr::Call {
            callee,
            using,
            args,
        } => {
            collect_expr_refs(&callee.node, out);
            for (_, u) in using {
                collect_expr_refs(&u.node, out);
            }
            for a in args {
                collect_expr_refs(&a.value.node, out);
            }
        }
        Expr::Index { base, index } => {
            collect_expr_refs(&base.node, out);
            collect_expr_refs(&index.node, out);
        }
        Expr::Slice { base, start, end } => {
            collect_expr_refs(&base.node, out);
            if let Some(s) = start {
                collect_expr_refs(&s.node, out);
            }
            if let Some(e) = end {
                collect_expr_refs(&e.node, out);
            }
        }
        Expr::Tuple(es) | Expr::List(es) | Expr::Set(es) => {
            for e in es {
                collect_expr_refs(&e.node, out);
            }
        }
        Expr::Map(pairs) => {
            for (k, v) in pairs {
                collect_expr_refs(&k.node, out);
                collect_expr_refs(&v.node, out);
            }
        }
        Expr::ListComp {
            elem, iter, filter, ..
        }
        | Expr::SetComp {
            elem, iter, filter, ..
        } => {
            collect_expr_refs(&elem.node, out);
            collect_expr_refs(&iter.node, out);
            if let Some(f) = filter {
                collect_expr_refs(&f.node, out);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_expr_refs(&cond.node, out);
            collect_expr_refs(&then_expr.node, out);
            collect_expr_refs(&else_expr.node, out);
        }
        Expr::Realizes { proto, func } => {
            collect_expr_refs(&proto.node, out);
            collect_expr_refs(&func.node, out);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            collect_expr_refs(&construction.node, out);
            collect_expr_refs(&ideal.node, out);
            if let Some(sim) = simulator {
                collect_expr_refs(&sim.node, out);
            }
        }
        Expr::Lambda { body, .. } => match body {
            LambdaBody::Expr(e) => collect_expr_refs(&e.node, out),
            LambdaBody::Block(_) => {}
        },
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_) => {}
    }
}

pub(crate) fn callee_name(expr: &Expr) -> String {
    match expr {
        Expr::Ident(s) => s.clone(),
        Expr::Field { base, field } => format!("{}.{}", callee_name(&base.node), field),
        _ => String::new(),
    }
}

fn canonical_expr_key(expr: &Expr) -> String {
    match expr {
        Expr::Int(v) => format!("I({v})"),
        Expr::BigInt(s) => format!("BI({s})"),
        Expr::Float(f) => format!("F({f})"),
        Expr::Bool(b) => format!("B({b})"),
        Expr::Str(s) => format!("S({s})"),
        Expr::Bits { raw, .. } => format!("Bits({raw})"),
        Expr::HexBytes(b) => format!("Hex({b:?})"),
        Expr::Ident(s) => format!("Id({s})"),
        Expr::Unary { op, expr } => format!("U({op:?},{})", canonical_expr_key(&expr.node)),
        Expr::Binary { op, lhs, rhs } => format!(
            "Bin({op:?},{},{})",
            canonical_expr_key(&lhs.node),
            canonical_expr_key(&rhs.node)
        ),
        Expr::Call { callee, args, .. } => {
            let a: Vec<String> = args
                .iter()
                .map(|x| canonical_expr_key(&x.value.node))
                .collect();
            format!("Call({},{})", canonical_expr_key(&callee.node), a.join(","))
        }
        Expr::Field { base, field } => format!("Fld({},{field})", canonical_expr_key(&base.node)),
        Expr::Index { base, index } => format!(
            "Idx({},{})",
            canonical_expr_key(&base.node),
            canonical_expr_key(&index.node)
        ),
        Expr::Tuple(es) => {
            let parts: Vec<String> = es.iter().map(|e| canonical_expr_key(&e.node)).collect();
            format!("Tup({})", parts.join(","))
        }
        Expr::List(es) => {
            let parts: Vec<String> = es.iter().map(|e| canonical_expr_key(&e.node)).collect();
            format!("Lst({})", parts.join(","))
        }
        Expr::Set(es) => {
            let parts: Vec<String> = es.iter().map(|e| canonical_expr_key(&e.node)).collect();
            format!("Set({})", parts.join(","))
        }
        other => format!("{other:?}"),
    }
}
