use proofoven_syntax::{Pattern, Spanned, Stmt, TopDecl, TypeExpr};
use std::collections::{BTreeMap, BTreeSet};

use super::canon_ir::{CanonExpr, is_internal_canon_callee};
use super::impure_fns::collect_impure_fns;
use super::inline_pure::{canon_expr_size, subst_canon_expr_map};
use super::lower_expr::lower_syntax_expr;
use super::purity::is_pure_expr_with_params;
use super::resolve_games::is_group_elem_type_expr;
use super::sexp::collides_with_builtin_crypto_head;

/// Verified-pure, non-recursive straight-line helper definition eligible for inlining during
/// game lowering (`Opus:RT-5-3`, e.g., `fn mask_group(msg: G, pad: G) -> G: return msg * pad`).
#[derive(Debug, Clone)]
pub struct PureFnDef {
    pub params: Vec<String>,
    pub return_expr: CanonExpr,
}

/// File/module-level declaration context used during game lowering (`RT-GW1-6`, `RT-GW1-7`):
/// - `user_defined_fns`: exact + lowercased names of all user-declared `fn`/`sbox` definitions so
///   shadowing builtin cryptographic operator names (`gmul`, `gexp`, `xor`, `e`, `pairing`, `h`,
///   `ro`, `ro_hash`, `chop`, `md_chop`, `ntt`, `intt`, etc.) NEVER lowers to builtin crypto ops.
/// - `declared_group_algebras`: when `Some(set)`, `App("field.<gen>", [Var(alg)])` is treated as
///   a group generator ONLY when `set.contains(alg)` and `!non_group_vars.contains(alg)`.
/// - `non_group_consts`: file/module-level `const` bindings whose declared type is not a group
///   element type, seeded into `non_group_vars`.
#[derive(Debug, Clone, Default)]
pub struct FileLowerContext {
    pub user_defined_fns: BTreeSet<String>,
    pub declared_group_algebras: Option<BTreeSet<String>>,
    pub non_group_consts: BTreeSet<String>,
    pub pure_fn_defs: BTreeMap<String, PureFnDef>,
}

impl FileLowerContext {
    pub fn is_user_defined_fn(&self, callee: &str) -> bool {
        self.user_defined_fns.contains(callee)
            || self.user_defined_fns.contains(&callee.to_ascii_lowercase())
    }

    pub fn is_group_algebra(&self, ident: &str) -> bool {
        if let Some(algebras) = &self.declared_group_algebras {
            algebras.contains(ident)
        } else {
            // Standalone unit-test lowering without file-level declarations: only accept
            // an unbound uppercase algebra identifier (e.g. `G.g`, `H.g`), never lowercase
            // local/struct variables like `b.g`.
            ident.chars().next().is_some_and(|c| c.is_ascii_uppercase())
        }
    }
}

fn is_group_algebra_kind_str(s: &str) -> bool {
    let low = s.to_ascii_lowercase();
    low.contains("group")
        || low.contains("curve")
        || low.contains("pairing")
        || low.contains("bilinear")
        || low.contains("primeorder")
}

fn is_non_group_algebra_kind_str(s: &str) -> bool {
    let low = s.to_ascii_lowercase();
    (low.contains("ring")
        || low.contains("field")
        || low.contains("poly")
        || low.contains("lattice")
        || low.contains("zmod"))
        && !is_group_algebra_kind_str(&low)
}

fn is_group_algebra_type_expr(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { path, .. } => path
            .last()
            .is_some_and(|seg| is_group_algebra_kind_str(seg)),
        _ => false,
    }
}

/// Collect file/module-level user function names, declared group algebras, and non-group constants
/// for sound game lowering (`RT-GW1-6`, `RT-GW1-7`).
pub fn collect_file_lower_context(decls: &[&Spanned<TopDecl>]) -> FileLowerContext {
    let mut user_defined_fns = BTreeSet::new();
    let mut declared_group_algebras = BTreeSet::new();
    let mut non_group_consts = BTreeSet::new();

    fn walk(
        decls: &[&Spanned<TopDecl>],
        user_fns: &mut BTreeSet<String>,
        group_algebras: &mut BTreeSet<String>,
        non_group_consts: &mut BTreeSet<String>,
    ) {
        for d in decls {
            match &d.node {
                TopDecl::Fn { name, .. } | TopDecl::SBox { name, .. } => {
                    user_fns.insert(name.clone());
                    user_fns.insert(name.to_ascii_lowercase());
                }
                TopDecl::Algebra {
                    name,
                    bounds,
                    alias,
                    body,
                    ..
                } => {
                    let alias_is_group = alias.as_ref().is_some_and(is_group_algebra_type_expr);
                    let bounds_is_group = bounds.iter().any(|b| is_group_algebra_kind_str(b));
                    let bounds_is_non_group =
                        !bounds.is_empty() && bounds.iter().all(|b| is_non_group_algebra_kind_str(b));
                    let alias_is_non_group = match alias {
                        Some(TypeExpr::Named { path, .. }) => path
                            .last()
                            .is_some_and(|s| is_non_group_algebra_kind_str(s)),
                        _ => false,
                    };
                    if alias_is_group
                        || bounds_is_group
                        || (!bounds_is_non_group && !alias_is_non_group)
                    {
                        group_algebras.insert(name.clone());
                    }
                    let refs: Vec<&Spanned<TopDecl>> = body.iter().collect();
                    walk(&refs, user_fns, group_algebras, non_group_consts);
                }
                TopDecl::Module { params, body, .. } | TopDecl::Scheme { params, body, .. } => {
                    for p in params {
                        if p.ty.as_ref().is_some_and(is_group_algebra_type_expr) {
                            group_algebras.insert(p.name.clone());
                        }
                    }
                    let refs: Vec<&Spanned<TopDecl>> = body.iter().collect();
                    walk(&refs, user_fns, group_algebras, non_group_consts);
                }
                TopDecl::Impl { body, .. } => {
                    let refs: Vec<&Spanned<TopDecl>> = body.iter().collect();
                    walk(&refs, user_fns, group_algebras, non_group_consts);
                }
                TopDecl::Assumption { params, .. } => {
                    for p in params {
                        let is_alg_param = p.ty.as_ref().is_some_and(is_group_algebra_type_expr)
                            || (p.ty.is_none()
                                && p.name
                                    .chars()
                                    .next()
                                    .is_some_and(|c| c.is_ascii_uppercase()));
                        if is_alg_param {
                            group_algebras.insert(p.name.clone());
                        }
                    }
                }
                TopDecl::Const { name, ty, .. } => {
                    if !ty.as_ref().is_some_and(is_group_elem_type_expr) {
                        non_group_consts.insert(name.clone());
                    }
                }
                _ => {}
            }
        }
    }

    walk(
        decls,
        &mut user_defined_fns,
        &mut declared_group_algebras,
        &mut non_group_consts,
    );

    let impure_fns = collect_impure_fns(decls);
    let pure_fn_defs = collect_pure_fn_defs(decls, &impure_fns);

    FileLowerContext {
        user_defined_fns,
        declared_group_algebras: Some(declared_group_algebras),
        non_group_consts,
        pure_fn_defs,
    }
}

fn collect_pure_fn_defs(
    decls: &[&Spanned<TopDecl>],
    impure_fns: &BTreeSet<String>,
) -> BTreeMap<String, PureFnDef> {
    let mut raw_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut raw_defs: BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])> = BTreeMap::new();
    let mut seen_fn_spans: BTreeSet<(usize, usize)> = BTreeSet::new();

    fn gather_defs<'a>(
        decls: &[&'a Spanned<TopDecl>],
        seen_fn_spans: &mut BTreeSet<(usize, usize)>,
        counts: &mut BTreeMap<String, usize>,
        defs: &mut BTreeMap<String, (Vec<String>, &'a [Spanned<Stmt>])>,
    ) {
        for d in decls {
            match &d.node {
                TopDecl::Fn {
                    name, params, body, ..
                } => {
                    // Flattened declaration lists (e.g. `prover.rs::collect_all_decls`) include
                    // both `TopDecl::Module` and its inner `TopDecl::Fn`; deduplicate by non-empty
                    // source span so a single module-scoped helper is not counted twice as ambiguous.
                    if d.span.start < d.span.end && !seen_fn_spans.insert((d.span.start, d.span.end))
                    {
                        continue;
                    }
                    *counts.entry(name.clone()).or_insert(0) += 1;
                    defs.insert(
                        name.clone(),
                        (
                            params.iter().map(|p| p.name.clone()).collect(),
                            body.as_slice(),
                        ),
                    );
                }
                TopDecl::Module { body, .. }
                | TopDecl::Scheme { body, .. }
                | TopDecl::Impl { body, .. }
                | TopDecl::Algebra { body, .. } => {
                    let refs: Vec<&'a Spanned<TopDecl>> = body.iter().collect();
                    gather_defs(&refs, seen_fn_spans, counts, defs);
                }
                _ => {}
            }
        }
    }
    gather_defs(decls, &mut seen_fn_spans, &mut raw_counts, &mut raw_defs);

    let mut candidates: BTreeMap<String, PureFnDef> = BTreeMap::new();
    for (name, (params, body)) in raw_defs {
        // Skip ambiguous homonymous functions, impure functions, or builtin-shadowing names.
        if raw_counts.get(&name).copied().unwrap_or(0) != 1
            || impure_fns.contains(&name)
            || collides_with_builtin_crypto_head(&name, params.len())
            || body.is_empty()
        {
            continue;
        }
        // Only straight-line pure assignments ending in a single `return`/`output` expression.
        let mut local_env: BTreeMap<String, CanonExpr> = BTreeMap::new();
        let mut seen_locals: BTreeSet<String> = params.iter().cloned().collect();
        let mut ret_expr: Option<CanonExpr> = None;
        let mut ok = true;
        for (idx, s) in body.iter().enumerate() {
            let is_last = idx + 1 == body.len();
            match &s.node {
                Stmt::Assign {
                    pattern: Pattern::Ident(v),
                    value,
                    ..
                } if !is_last && !seen_locals.contains(v) => {
                    let ce = lower_syntax_expr(&value.node);
                    let expanded = subst_canon_expr_map(&ce, &local_env);
                    if canon_expr_size(&expanded) > 64 {
                        ok = false;
                        break;
                    }
                    seen_locals.insert(v.clone());
                    local_env.insert(v.clone(), expanded);
                }
                Stmt::Return(Some(e)) | Stmt::Output(e) if is_last => {
                    let ce = lower_syntax_expr(&e.node);
                    ret_expr = Some(subst_canon_expr_map(&ce, &local_env));
                }
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        if !ok {
            continue;
        }
        let Some(return_expr) = ret_expr else {
            continue;
        };
        if canon_expr_size(&return_expr) > 64 {
            continue;
        }
        let mut eff_check = impure_fns.clone();
        eff_check.extend(params.iter().cloned());
        if !is_pure_expr_with_params(&return_expr, &eff_check) {
            continue;
        }
        candidates.insert(name, PureFnDef { params, return_expr });
    }

    // Remove recursive / mutually recursive helpers (cycle detection on call graph).
    fn expr_callees(e: &CanonExpr, out: &mut BTreeSet<String>) {
        match e {
            CanonExpr::Call { callee, args } => {
                if !is_internal_canon_callee(callee) {
                    out.insert(callee.clone());
                }
                for a in args {
                    expr_callees(a, out);
                }
            }
            CanonExpr::Unary { expr, .. } => expr_callees(expr, out),
            CanonExpr::Binary { lhs, rhs, .. } => {
                expr_callees(lhs, out);
                expr_callees(rhs, out);
            }
            CanonExpr::Tuple(xs) => {
                for x in xs {
                    expr_callees(x, out);
                }
            }
            CanonExpr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                expr_callees(cond, out);
                expr_callees(then_expr, out);
                expr_callees(else_expr, out);
            }
            CanonExpr::Lambda { body, .. } => expr_callees(body, out),
            CanonExpr::MatchArmAssign { value, .. } => expr_callees(value, out),
            CanonExpr::StmtMatch { scrutinee, arms } => {
                expr_callees(scrutinee, out);
                for arm in arms {
                    expr_callees(arm, out);
                }
            }
            CanonExpr::BranchDepthCutoff { captured, .. } => {
                for c in captured {
                    expr_callees(c, out);
                }
            }
            CanonExpr::Int(_) | CanonExpr::Bool(_) | CanonExpr::Str(_) | CanonExpr::Var(_) => {}
        }
    }

    fn has_cycle(
        node: &str,
        graph: &BTreeMap<String, BTreeSet<String>>,
        visiting: &mut BTreeSet<String>,
        visited: &mut BTreeSet<String>,
    ) -> bool {
        if visiting.contains(node) {
            return true;
        }
        if visited.contains(node) {
            return false;
        }
        visiting.insert(node.to_string());
        if let Some(nexts) = graph.get(node) {
            for nx in nexts {
                if graph.contains_key(nx) && has_cycle(nx, graph, visiting, visited) {
                    return true;
                }
            }
        }
        visiting.remove(node);
        visited.insert(node.to_string());
        false
    }

    let mut graph: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (name, def) in &candidates {
        let mut cs = BTreeSet::new();
        expr_callees(&def.return_expr, &mut cs);
        graph.insert(name.clone(), cs);
    }
    candidates.retain(|name, _| {
        let mut visiting = BTreeSet::new();
        let mut visited = BTreeSet::new();
        !has_cycle(name, &graph, &mut visiting, &mut visited)
    });
    candidates
}

