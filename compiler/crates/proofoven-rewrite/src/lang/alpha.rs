use super::ast::CryptoLang;
use egg::{Id, Language, RecExpr, Symbol};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy)]
enum BinderKind {
    Sample,
    FrameBind,
    GameLet,
    EffectBind,
}

impl BinderKind {
    fn from_node(node: &CryptoLang) -> Option<(Self, Id, Id, Id)> {
        match node {
            CryptoLang::Sample([v, d, b]) => Some((Self::Sample, *v, *d, *b)),
            CryptoLang::FrameBind([v, d, b]) => Some((Self::FrameBind, *v, *d, *b)),
            CryptoLang::GameLet([v, d, b]) => Some((Self::GameLet, *v, *d, *b)),
            CryptoLang::EffectBind([v, d, b]) => Some((Self::EffectBind, *v, *d, *b)),
            _ => None,
        }
    }

    fn build(self, v: Id, d: Id, b: Id) -> CryptoLang {
        match self {
            Self::Sample => CryptoLang::Sample([v, d, b]),
            Self::FrameBind => CryptoLang::FrameBind([v, d, b]),
            Self::GameLet => CryptoLang::GameLet([v, d, b]),
            Self::EffectBind => CryptoLang::EffectBind([v, d, b]),
        }
    }
}

/// Parse an s-expression string into a `RecExpr<CryptoLang>`.
pub fn parse_expr(s: &str) -> Result<RecExpr<CryptoLang>, String> {
    let trimmed = s.trim();
    if trimmed.is_empty() {
        return Err("empty s-expression".to_string());
    }
    trimmed
        .parse::<RecExpr<CryptoLang>>()
        .map_err(|e| format!("failed to parse CryptoLang s-expression '{trimmed}': {e}"))
}

/// Extract the root node ID of a non-empty `RecExpr`.
pub fn root_id(expr: &RecExpr<CryptoLang>) -> Id {
    Id::from(expr.as_ref().len() - 1)
}

/// Compute exact free variables of a concrete `RecExpr<CryptoLang>`.
pub fn recexpr_free_vars(expr: &RecExpr<CryptoLang>) -> BTreeSet<Symbol> {
    let mut out = BTreeSet::new();
    let mut bound = BTreeMap::<Symbol, usize>::new();
    collect_free_vars(expr, root_id(expr), &mut bound, &mut out);
    out
}

fn collect_free_vars(
    expr: &RecExpr<CryptoLang>,
    id: Id,
    bound: &mut BTreeMap<Symbol, usize>,
    out: &mut BTreeSet<Symbol>,
) {
    match &expr[id] {
        CryptoLang::Symbol(sym) => {
            if bound.get(sym).copied().unwrap_or(0) == 0 {
                out.insert(*sym);
            }
        }
        CryptoLang::Sample([var, dist, body])
        | CryptoLang::FrameBind([var, dist, body])
        | CryptoLang::GameLet([var, dist, body])
        | CryptoLang::EffectBind([var, dist, body]) => {
            // `dist` is evaluated in the outer scope.
            collect_free_vars(expr, *dist, bound, out);
            if let CryptoLang::Symbol(binder) = expr[*var] {
                *bound.entry(binder).or_insert(0) += 1;
                collect_free_vars(expr, *body, bound, out);
                if let Some(c) = bound.get_mut(&binder) {
                    *c -= 1;
                    if *c == 0 {
                        bound.remove(&binder);
                    }
                }
            } else {
                collect_free_vars(expr, *var, bound, out);
                collect_free_vars(expr, *body, bound, out);
            }
        }
        other => {
            for child in other.children() {
                collect_free_vars(expr, *child, bound, out);
            }
        }
    }
}

/// Compute exact syntactic free-variable multiplicities of a concrete `RecExpr<CryptoLang>`.
pub fn recexpr_var_counts(expr: &RecExpr<CryptoLang>) -> BTreeMap<Symbol, usize> {
    let mut out = BTreeMap::new();
    let mut bound = BTreeMap::<Symbol, usize>::new();
    collect_var_counts(expr, root_id(expr), &mut bound, &mut out);
    out
}

fn collect_var_counts(
    expr: &RecExpr<CryptoLang>,
    id: Id,
    bound: &mut BTreeMap<Symbol, usize>,
    out: &mut BTreeMap<Symbol, usize>,
) {
    match &expr[id] {
        CryptoLang::Symbol(sym) => {
            if bound.get(sym).copied().unwrap_or(0) == 0 {
                *out.entry(*sym).or_insert(0) += 1;
            }
        }
        CryptoLang::Sample([var, dist, body])
        | CryptoLang::FrameBind([var, dist, body])
        | CryptoLang::GameLet([var, dist, body])
        | CryptoLang::EffectBind([var, dist, body]) => {
            collect_var_counts(expr, *dist, bound, out);
            if let CryptoLang::Symbol(binder) = expr[*var] {
                *bound.entry(binder).or_insert(0) += 1;
                collect_var_counts(expr, *body, bound, out);
                if let Some(c) = bound.get_mut(&binder) {
                    *c -= 1;
                    if *c == 0 {
                        bound.remove(&binder);
                    }
                }
            } else {
                collect_var_counts(expr, *var, bound, out);
                collect_var_counts(expr, *body, bound, out);
            }
        }
        other => {
            for child in other.children() {
                collect_var_counts(expr, *child, bound, out);
            }
        }
    }
}

/// Compute exact free-variable multiplicities in a subtree `id` of `expr`.
pub fn subtree_var_counts(expr: &RecExpr<CryptoLang>, id: Id) -> BTreeMap<Symbol, usize> {
    let mut out = BTreeMap::new();
    let mut bound = BTreeMap::new();
    collect_var_counts(expr, id, &mut bound, &mut out);
    out
}

/// Compute exact free variables in a subtree `id` of `expr`.
pub fn subtree_free_vars(expr: &RecExpr<CryptoLang>, id: Id) -> BTreeSet<Symbol> {
    let mut out = BTreeSet::new();
    let mut bound = BTreeMap::new();
    collect_free_vars(expr, id, &mut bound, &mut out);
    out
}

/// Pick a binder prefix that cannot collide with any free variable in `expr`.
fn choose_fresh_prefix(expr: &RecExpr<CryptoLang>) -> String {
    let fvs = recexpr_free_vars(expr);
    let mut prefix = "__b".to_string();
    while fvs.iter().any(|s| s.as_str().starts_with(&prefix)) {
        prefix.push('_');
    }
    prefix
}

/// De Bruijn alpha-normalization: canonically renames every bound variable in `(sample v dist body)`
/// to `__b0`, `__b1`, ... (choosing extra underscores if needed to avoid colliding with free vars).
/// Two expressions are alpha-equivalent iff their `alpha_normalize` outputs are structurally equal.
pub fn alpha_normalize(expr: &RecExpr<CryptoLang>) -> RecExpr<CryptoLang> {
    let prefix = choose_fresh_prefix(expr);
    let mut out = RecExpr::default();
    let mut env: Vec<(Symbol, Symbol)> = Vec::new();
    alpha_norm_rec(expr, root_id(expr), 0, &prefix, &mut env, &mut out);
    out
}

fn alpha_norm_rec(
    expr: &RecExpr<CryptoLang>,
    id: Id,
    depth: usize,
    prefix: &str,
    env: &mut Vec<(Symbol, Symbol)>,
    out: &mut RecExpr<CryptoLang>,
) -> Id {
    match &expr[id] {
        CryptoLang::Symbol(sym) => {
            let mapped = env
                .iter()
                .rev()
                .find(|(orig, _)| orig == sym)
                .map(|(_, canon)| *canon)
                .unwrap_or(*sym);
            out.add(CryptoLang::Symbol(mapped))
        }
        node => {
            if let Some((kind, var, dist, body)) = BinderKind::from_node(node) {
                // Normalize `dist` under the outer environment (before binding `var`).
                let dist_id = alpha_norm_rec(expr, dist, depth, prefix, env, out);
                if let CryptoLang::Symbol(orig_var) = expr[var] {
                    let suffix = orig_var
                        .as_str()
                        .rfind("$t$")
                        .map(|idx| &orig_var.as_str()[idx..])
                        .unwrap_or("");
                    let canon_var = Symbol::from(format!("{prefix}{depth}{suffix}"));
                    let var_id = out.add(CryptoLang::Symbol(canon_var));
                    env.push((orig_var, canon_var));
                    let body_id = alpha_norm_rec(expr, body, depth + 1, prefix, env, out);
                    env.pop();
                    out.add(kind.build(var_id, dist_id, body_id))
                } else {
                    let var_id = alpha_norm_rec(expr, var, depth, prefix, env, out);
                    let body_id = alpha_norm_rec(expr, body, depth, prefix, env, out);
                    out.add(kind.build(var_id, dist_id, body_id))
                }
            } else {
                let cloned = node.clone().map_children(|c| alpha_norm_rec(expr, c, depth, prefix, env, out));
                out.add(cloned)
            }
        }
    }
}

/// Check exact capture-avoiding alpha-equivalence between two `CryptoLang` expressions.
pub fn alpha_equiv(a: &RecExpr<CryptoLang>, b: &RecExpr<CryptoLang>) -> bool {
    let na = alpha_normalize(a);
    let nb = alpha_normalize(b);
    na.to_string() == nb.to_string()
}

/// Extract the subtree rooted at `id` into a standalone `RecExpr<CryptoLang>`.
pub fn extract_subtree(expr: &RecExpr<CryptoLang>, id: Id) -> RecExpr<CryptoLang> {
    let mut out = RecExpr::default();
    copy_subtree(expr, id, &mut out);
    out
}

fn copy_subtree(expr: &RecExpr<CryptoLang>, id: Id, out: &mut RecExpr<CryptoLang>) -> Id {
    let cloned = expr[id].clone().map_children(|c| copy_subtree(expr, c, out));
    out.add(cloned)
}

/// Collect distinct bound variable names in order of first appearance (for alpha-renaming checks).
pub fn bound_var_names(expr: &RecExpr<CryptoLang>) -> Vec<Symbol> {
    let mut out = Vec::new();
    collect_bound_names(expr, root_id(expr), &mut out);
    out
}

fn collect_bound_names(expr: &RecExpr<CryptoLang>, id: Id, out: &mut Vec<Symbol>) {
    match &expr[id] {
        CryptoLang::Sample([var, dist, body])
        | CryptoLang::FrameBind([var, dist, body])
        | CryptoLang::GameLet([var, dist, body])
        | CryptoLang::EffectBind([var, dist, body]) => {
            collect_bound_names(expr, *dist, out);
            if let CryptoLang::Symbol(sym) = expr[*var] {
                if !out.contains(&sym) {
                    out.push(sym);
                }
            }
            collect_bound_names(expr, *body, out);
        }
        other => {
            for child in other.children() {
                collect_bound_names(expr, *child, out);
            }
        }
    }
}

/// Rename bound variables of `expr` positionally according to `mapping` (preserving free vars).
pub fn rename_bound_vars(expr: &RecExpr<CryptoLang>, target_names: &[Symbol]) -> RecExpr<CryptoLang> {
    let mut out = RecExpr::default();
    let mut env: Vec<(Symbol, Symbol)> = Vec::new();
    let mut next_idx = 0usize;
    rename_bound_rec(expr, root_id(expr), target_names, &mut next_idx, &mut env, &mut out);
    out
}

fn rename_bound_rec(
    expr: &RecExpr<CryptoLang>,
    id: Id,
    target_names: &[Symbol],
    next_idx: &mut usize,
    env: &mut Vec<(Symbol, Symbol)>,
    out: &mut RecExpr<CryptoLang>,
) -> Id {
    match &expr[id] {
        CryptoLang::Symbol(sym) => {
            let mapped = env
                .iter()
                .rev()
                .find(|(orig, _)| orig == sym)
                .map(|(_, canon)| *canon)
                .unwrap_or(*sym);
            out.add(CryptoLang::Symbol(mapped))
        }
        node => {
            if let Some((kind, var, dist, body)) = BinderKind::from_node(node) {
                let dist_id = rename_bound_rec(expr, dist, target_names, next_idx, env, out);
                if let CryptoLang::Symbol(orig_var) = expr[var] {
                    let new_var = target_names.get(*next_idx).copied().unwrap_or(orig_var);
                    *next_idx += 1;
                    let var_id = out.add(CryptoLang::Symbol(new_var));
                    env.push((orig_var, new_var));
                    let body_id = rename_bound_rec(expr, body, target_names, next_idx, env, out);
                    env.pop();
                    out.add(kind.build(var_id, dist_id, body_id))
                } else {
                    let var_id = rename_bound_rec(expr, var, target_names, next_idx, env, out);
                    let body_id = rename_bound_rec(expr, body, target_names, next_idx, env, out);
                    out.add(kind.build(var_id, dist_id, body_id))
                }
            } else {
                let cloned = node
                    .clone()
                    .map_children(|c| rename_bound_rec(expr, c, target_names, next_idx, env, out));
                out.add(cloned)
            }
        }
    }
}
