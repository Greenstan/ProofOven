use super::types::{CryptoConst, CryptoExpr, ExprLimitError};
use std::collections::{BTreeMap, BTreeSet};

/// Iteratively validate expression depth and total AST node count without risking stack overflow.
pub fn validate_expr_limits(
    expr: &CryptoExpr,
    max_depth: usize,
    max_nodes: usize,
) -> Result<(usize, usize), ExprLimitError> {
    let mut stack: Vec<(&CryptoExpr, usize)> = vec![(expr, 1)];
    let mut seen_depth = 0usize;
    let mut nodes = 0usize;

    while let Some((cur, depth)) = stack.pop() {
        if depth > max_depth {
            return Err(ExprLimitError::DepthExceeded { depth, max_depth });
        }
        nodes += 1;
        if nodes > max_nodes {
            return Err(ExprLimitError::NodesExceeded { nodes, max_nodes });
        }
        if depth > seen_depth {
            seen_depth = depth;
        }
        match cur {
            CryptoExpr::Var(_) | CryptoExpr::Const(_) => {}
            CryptoExpr::UnOp(_, e) => stack.push((e, depth + 1)),
            CryptoExpr::BinOp(_, l, r) => {
                stack.push((r, depth + 1));
                stack.push((l, depth + 1));
            }
            CryptoExpr::LetBind(_, val, body) => {
                stack.push((body, depth + 1));
                stack.push((val, depth + 1));
            }
            CryptoExpr::Sample(_, _, body) => {
                stack.push((body, depth + 1));
            }
            CryptoExpr::App(_, args) => {
                for a in args.iter().rev() {
                    stack.push((a, depth + 1));
                }
            }
        }
    }

    Ok((seen_depth, nodes))
}

/// Check whether `var` occurs free in `expr` (respecting `LetBind` and `Sample` binders).
pub fn has_free_var(var: &str, expr: &CryptoExpr) -> bool {
    match expr {
        CryptoExpr::Var(y) => y == var,
        CryptoExpr::Const(_) => false,
        CryptoExpr::UnOp(_, e) => has_free_var(var, e),
        CryptoExpr::BinOp(_, l, r) => has_free_var(var, l) || has_free_var(var, r),
        CryptoExpr::LetBind(y, val, body) => {
            has_free_var(var, val) || (y != var && has_free_var(var, body))
        }
        CryptoExpr::Sample(y, _, body) => y != var && has_free_var(var, body),
        CryptoExpr::App(_, args) => args.iter().any(|a| has_free_var(var, a)),
    }
}

/// Collect all variable names (free or bound) appearing in `expr`.
pub(super) fn collect_all_vars(expr: &CryptoExpr, out: &mut BTreeSet<String>) {
    match expr {
        CryptoExpr::Var(y) => {
            out.insert(y.clone());
        }
        CryptoExpr::Const(_) => {}
        CryptoExpr::UnOp(_, e) => collect_all_vars(e, out),
        CryptoExpr::BinOp(_, l, r) => {
            collect_all_vars(l, out);
            collect_all_vars(r, out);
        }
        CryptoExpr::LetBind(y, val, body) => {
            out.insert(y.clone());
            collect_all_vars(val, out);
            collect_all_vars(body, out);
        }
        CryptoExpr::Sample(y, _, body) => {
            out.insert(y.clone());
            collect_all_vars(body, out);
        }
        CryptoExpr::App(_, args) => {
            for a in args {
                collect_all_vars(a, out);
            }
        }
    }
}

/// Rename free occurrences of `old_name` to `new_name` in `expr`.
pub fn rename_free_var(old_name: &str, new_name: &str, expr: &CryptoExpr) -> CryptoExpr {
    match expr {
        CryptoExpr::Var(y) => {
            if y == old_name {
                CryptoExpr::Var(new_name.to_string())
            } else {
                expr.clone()
            }
        }
        CryptoExpr::Const(_) => expr.clone(),
        CryptoExpr::UnOp(op, e) => {
            CryptoExpr::UnOp(*op, Box::new(rename_free_var(old_name, new_name, e)))
        }
        CryptoExpr::BinOp(op, l, r) => CryptoExpr::BinOp(
            *op,
            Box::new(rename_free_var(old_name, new_name, l)),
            Box::new(rename_free_var(old_name, new_name, r)),
        ),
        CryptoExpr::LetBind(y, val, body) => {
            let val_r = rename_free_var(old_name, new_name, val);
            let body_r = if y == old_name {
                (**body).clone()
            } else {
                rename_free_var(old_name, new_name, body)
            };
            CryptoExpr::LetBind(y.clone(), Box::new(val_r), Box::new(body_r))
        }
        CryptoExpr::Sample(y, dist, body) => {
            let body_r = if y == old_name {
                (**body).clone()
            } else {
                rename_free_var(old_name, new_name, body)
            };
            CryptoExpr::Sample(y.clone(), dist.clone(), Box::new(body_r))
        }
        CryptoExpr::App(f, args) => CryptoExpr::App(
            f.clone(),
            args.iter()
                .map(|a| rename_free_var(old_name, new_name, a))
                .collect(),
        ),
    }
}

pub(super) fn fresh_var(base: &str, avoid: &BTreeSet<String>) -> String {
    let mut idx = 0usize;
    loop {
        let candidate = format!("{base}_{idx}");
        if !avoid.contains(&candidate) {
            return candidate;
        }
        idx += 1;
    }
}

/// Capture-avoiding simultaneous substitution of `subst` into `expr`.
///
/// Whenever substituting into the body of a `LetBind(x, ...)` or `Sample(x, ...)` would
/// capture a free occurrence of `x` inside any substituted term, the binder `x` is
/// alpha-renamed to a guaranteed-fresh identifier before descending into the body.
pub fn subst_expr(subst: &BTreeMap<String, CryptoExpr>, expr: &CryptoExpr) -> CryptoExpr {
    match expr {
        CryptoExpr::Var(x) => subst.get(x).cloned().unwrap_or_else(|| expr.clone()),
        CryptoExpr::Const(_) => expr.clone(),
        CryptoExpr::UnOp(op, e) => CryptoExpr::UnOp(*op, Box::new(subst_expr(subst, e))),
        CryptoExpr::BinOp(op, l, r) => CryptoExpr::BinOp(
            *op,
            Box::new(subst_expr(subst, l)),
            Box::new(subst_expr(subst, r)),
        ),
        CryptoExpr::LetBind(x, val, body) => {
            let val_s = subst_expr(subst, val);
            let mut inner_subst: BTreeMap<String, CryptoExpr> = BTreeMap::new();
            let mut would_capture = false;
            for (k, v) in subst {
                if k != x && has_free_var(k, body) {
                    if has_free_var(x, v) {
                        would_capture = true;
                    }
                    inner_subst.insert(k.clone(), v.clone());
                }
            }
            if would_capture {
                let mut avoid = BTreeSet::new();
                avoid.insert(x.clone());
                collect_all_vars(body, &mut avoid);
                for v in inner_subst.values() {
                    collect_all_vars(v, &mut avoid);
                }
                let x_fresh = fresh_var(x, &avoid);
                let renamed_body = rename_free_var(x, &x_fresh, body);
                CryptoExpr::LetBind(
                    x_fresh,
                    Box::new(val_s),
                    Box::new(subst_expr(&inner_subst, &renamed_body)),
                )
            } else {
                CryptoExpr::LetBind(
                    x.clone(),
                    Box::new(val_s),
                    Box::new(subst_expr(&inner_subst, body)),
                )
            }
        }
        CryptoExpr::Sample(x, dist, body) => {
            let mut inner_subst: BTreeMap<String, CryptoExpr> = BTreeMap::new();
            let mut would_capture = false;
            for (k, v) in subst {
                if k != x && has_free_var(k, body) {
                    if has_free_var(x, v) {
                        would_capture = true;
                    }
                    inner_subst.insert(k.clone(), v.clone());
                }
            }
            if would_capture {
                let mut avoid = BTreeSet::new();
                avoid.insert(x.clone());
                collect_all_vars(body, &mut avoid);
                for v in inner_subst.values() {
                    collect_all_vars(v, &mut avoid);
                }
                let x_fresh = fresh_var(x, &avoid);
                let renamed_body = rename_free_var(x, &x_fresh, body);
                CryptoExpr::Sample(
                    x_fresh,
                    dist.clone(),
                    Box::new(subst_expr(&inner_subst, &renamed_body)),
                )
            } else {
                CryptoExpr::Sample(
                    x.clone(),
                    dist.clone(),
                    Box::new(subst_expr(&inner_subst, body)),
                )
            }
        }
        CryptoExpr::App(f, args) => CryptoExpr::App(
            f.clone(),
            args.iter().map(|a| subst_expr(subst, a)).collect(),
        ),
    }
}

/// Verified pattern matcher respecting pattern-bound variables (`LetBind` / `Sample` binders).
///
/// Bound variables in `pat` (e.g. `k` in `Sample("k", "BitVec", ...)`) must match `Var(k)`
/// literally; free pattern metavariables bind consistently in `subst`.
pub fn match_pat(
    pat: &CryptoExpr,
    target: &CryptoExpr,
    subst: &mut BTreeMap<String, CryptoExpr>,
) -> bool {
    let mut bound = BTreeSet::new();
    match_pat_rec(pat, target, subst, &mut bound)
}

fn match_pat_rec<'a>(
    pat: &'a CryptoExpr,
    target: &CryptoExpr,
    subst: &mut BTreeMap<String, CryptoExpr>,
    bound: &mut BTreeSet<&'a str>,
) -> bool {
    match (pat, target) {
        (CryptoExpr::Var(x), _) => {
            if bound.contains(x.as_str()) {
                return matches!(target, CryptoExpr::Var(y) if y == x);
            }
            match subst.get(x) {
                Some(existing) => existing == target,
                None => {
                    subst.insert(x.clone(), target.clone());
                    true
                }
            }
        }
        (CryptoExpr::Const(c1), CryptoExpr::Const(c2)) => c1 == c2,
        (CryptoExpr::UnOp(o1, p), CryptoExpr::UnOp(o2, t)) => {
            o1 == o2 && match_pat_rec(p, t, subst, bound)
        }
        (CryptoExpr::BinOp(o1, p1, p2), CryptoExpr::BinOp(o2, t1, t2)) => {
            o1 == o2
                && match_pat_rec(p1, t1, subst, bound)
                && match_pat_rec(p2, t2, subst, bound)
        }
        (CryptoExpr::LetBind(x1, r1, b1), CryptoExpr::LetBind(x2, r2, b2)) => {
            if x1 != x2 || !match_pat_rec(r1, r2, subst, bound) {
                return false;
            }
            let inserted = bound.insert(x1.as_str());
            let ok = match_pat_rec(b1, b2, subst, bound);
            if inserted {
                bound.remove(x1.as_str());
            }
            ok
        }
        (CryptoExpr::Sample(x1, d1, b1), CryptoExpr::Sample(x2, d2, b2)) => {
            if x1 != x2 || d1 != d2 {
                return false;
            }
            let inserted = bound.insert(x1.as_str());
            let ok = match_pat_rec(b1, b2, subst, bound);
            if inserted {
                bound.remove(x1.as_str());
            }
            ok
        }
        (CryptoExpr::App(f1, ps), CryptoExpr::App(f2, ts)) => {
            f1 == f2
                && ps.len() == ts.len()
                && ps
                    .iter()
                    .zip(ts.iter())
                    .all(|(p, t)| match_pat_rec(p, t, subst, bound))
        }
        _ => false,
    }
}

/// Extract the canonical key-pair provenance tag `<id>` from a variable name with exact
/// role prefix `<role>$kp$<id>` where `<id>` is non-empty ASCII alphanumeric/underscore
/// (matching Lean `CryptoExpr.extractCanonicalKeyPairId` 1-to-1, closing `RT3-2-1`).
pub fn extract_canonical_key_pair_id<'a>(role: &str, name: &'a str) -> Option<&'a str> {
    let rest = name.strip_prefix(role)?.strip_prefix("$kp$")?;
    if !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
        Some(rest)
    } else {
        None
    }
}

/// Returns `true` iff `expr` contains ZERO free variables (`Opus R2-5`, matching
/// Lean `CryptoExpr.isClosedExpr []` 1-to-1).
pub fn is_closed_expr(expr: &CryptoExpr) -> bool {
    fn rec<'a>(expr: &'a CryptoExpr, bound: &mut BTreeSet<&'a str>) -> bool {
        match expr {
            CryptoExpr::Var(x) => bound.contains(x.as_str()),
            CryptoExpr::Const(_) => true,
            CryptoExpr::UnOp(_, e) => rec(e, bound),
            CryptoExpr::BinOp(_, l, r) => rec(l, bound) && rec(r, bound),
            CryptoExpr::LetBind(x, r, b) => {
                if !rec(r, bound) {
                    return false;
                }
                let inserted = bound.insert(x.as_str());
                let ok = rec(b, bound);
                if inserted {
                    bound.remove(x.as_str());
                }
                ok
            }
            CryptoExpr::Sample(x, _, b) => {
                let inserted = bound.insert(x.as_str());
                let ok = rec(b, bound);
                if inserted {
                    bound.remove(x.as_str());
                }
                ok
            }
            CryptoExpr::App(_, args) => args.iter().all(|a| rec(a, bound)),
        }
    }
    rec(expr, &mut BTreeSet::new())
}

/// Pure concrete public constants permitted in `indep_reject_param(...)` (`EXT-GW5-79`).
/// Strictly rejects variables, opaque nullary applications, and symbolic/sentinel constants.
pub fn is_pure_public_const(expr: &CryptoExpr) -> bool {
    matches!(
        expr,
        CryptoExpr::Const(CryptoConst::Zero | CryptoConst::One | CryptoConst::Nat(_))
    )
}

/// Check whether `expr` contains any `.Sample` node (pure/deterministic expressions return `false`).
pub fn has_sample(expr: &CryptoExpr) -> bool {
    match expr {
        CryptoExpr::Var(_) | CryptoExpr::Const(_) => false,
        CryptoExpr::UnOp(_, e) => has_sample(e),
        CryptoExpr::BinOp(_, l, r) => has_sample(l) || has_sample(r),
        CryptoExpr::LetBind(_, r, b) => has_sample(r) || has_sample(b),
        CryptoExpr::Sample(_, _, _) => true,
        CryptoExpr::App(_, args) => args.iter().any(has_sample),
    }
}
