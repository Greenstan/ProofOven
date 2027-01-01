use proofoven_rewrite::RewriteProofTrace;
use std::collections::{BTreeMap, BTreeSet};

use super::deep_crypto::{DeepCryptoBinOp, DeepCryptoExpr};
use super::dist_enc::{dist_free_vars, dist_has_free_var};

/// Result of direct semantic equivalence checking between two adjacent `.oven` game ASTs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GameEquivResult {
    /// Games are identical after ProofFrog-style AST canonicalization (zero rewrite steps needed).
    CanonIdentical {
        lhs_expr: DeepCryptoExpr,
        rhs_expr: DeepCryptoExpr,
    },
    /// Games lowered to `CryptoExpr` and proved equivalent by `proofoven-rewrite` with a verified trace.
    RewriteProved {
        lhs_expr: DeepCryptoExpr,
        rhs_expr: DeepCryptoExpr,
        trace: RewriteProofTrace,
    },
    /// Games could not be proved equivalent.
    NotEquivalent {
        lhs_expr: DeepCryptoExpr,
        rhs_expr: DeepCryptoExpr,
        reason: String,
        /// Present when the failure is a fail-closed unchecked gap (unknown
        /// width/modulus or a residual lowering/parse gap), not a proven mismatch.
        unchecked_reason: Option<String>,
    },
}

/// Normalize binder names inside `Sample` nodes to match `CryptoExpr.lean` rule templates
/// (`k` for BitVec/ZMod OTP/add masking, `r` for `gexp` blinding) when comparing via e-graph.
/// Preserves any `$t$...` type tag suffix on `var` (`R3-PRV-06`).
pub(super) fn normalize_sample_binders_for_rewrite(expr: &DeepCryptoExpr) -> DeepCryptoExpr {
    match expr {
        DeepCryptoExpr::Sample(var, dist, body) => {
            let nb = normalize_sample_binders_for_rewrite(body);
            // RT-W1-2: Only normalize to `"r"` when `var` is actually free in a `Gexp` body;
            // dead samples (`!nb.has_free_var(var)`) must normalize to `"k"` to match
            // `rw_dead_sample_elim` / `rw_dead_sample_elim_zq` in `CryptoExpr.lean`.
            let base_target = match (&nb, dist.as_str()) {
                (DeepCryptoExpr::BinOp(DeepCryptoBinOp::Gexp, _, _), _) if nb.has_free_var(var) => {
                    "r"
                }
                _ => "k",
            };
            let suffix = var.rfind("$t$").map(|i| &var[i..]).unwrap_or("");
            let target_var = format!("{base_target}{suffix}");
            if *var == target_var || nb.has_any_var(&target_var) || nb.has_any_var(base_target) {
                DeepCryptoExpr::Sample(var.clone(), dist.clone(), Box::new(nb))
            } else {
                let renamed = nb.subst_var(var, &DeepCryptoExpr::Var(target_var.clone()));
                DeepCryptoExpr::Sample(target_var, dist.clone(), Box::new(renamed))
            }
        }
        DeepCryptoExpr::UnOp(op, e) => {
            DeepCryptoExpr::UnOp(*op, Box::new(normalize_sample_binders_for_rewrite(e)))
        }
        DeepCryptoExpr::BinOp(op, l, r) => DeepCryptoExpr::BinOp(
            *op,
            Box::new(normalize_sample_binders_for_rewrite(l)),
            Box::new(normalize_sample_binders_for_rewrite(r)),
        ),
        DeepCryptoExpr::LetBind(x, r, b) => DeepCryptoExpr::LetBind(
            x.clone(),
            Box::new(normalize_sample_binders_for_rewrite(r)),
            Box::new(normalize_sample_binders_for_rewrite(b)),
        ),
        DeepCryptoExpr::App(f, args) => DeepCryptoExpr::App(
            f.clone(),
            args.iter()
                .map(normalize_sample_binders_for_rewrite)
                .collect(),
        ),
        atom => atom.clone(),
    }
}

/// KI-01: renumber generated binders canonically on both sides of an equivalence check.
///
/// `alpha_rename_stmts` numbers every binder, pure assignments included, before
/// `lower_canon_stmts_rec` inlines the pure assignments, so two alpha-equivalent games can keep
/// different generated names (an `effect_bind` binder `_v9` on one side, `_v8` on the other)
/// and egg then compares them as different symbols. This renames every generated (`_v…`)
/// binder of `Sample`, `LetBind` and `effect_bind` to `_c<n>` in pre-order, keeping its `$t$…`
/// type tag. New names are fresh against every identifier on both sides, so a renaming can
/// never capture a free variable: the result is alpha-equivalent to the input.
/// KI-02 Part 2: Canonicalize independent-sample order modulo commuting past unused effects
/// (`effect_bind`, `LetBind`) and deterministic first-use ordering in the body.
/// Sound because a sample `x <-$ D` with `x ∉ fv(e)` commutes with `effect_bind(y, e, ...)`
/// and with any other independent sample.
fn float_independent_samples_outward(expr: &DeepCryptoExpr) -> DeepCryptoExpr {
    match expr {
        DeepCryptoExpr::Sample(x, d, b) => {
            let b2 = float_independent_samples_outward(b);
            DeepCryptoExpr::Sample(x.clone(), d.clone(), Box::new(b2))
        }
        DeepCryptoExpr::LetBind(y, rhs, body) => {
            let rhs2 = float_independent_samples_outward(rhs);
            let body2 = float_independent_samples_outward(body);
            let mut floated = Vec::new();
            let mut cur = body2;
            while let DeepCryptoExpr::Sample(x, d, inner) = cur {
                if x != *y && !rhs2.has_free_var(&x) && !dist_has_free_var(&d, y) {
                    floated.push((x, d));
                    cur = *inner;
                } else {
                    cur = DeepCryptoExpr::Sample(x, d, inner);
                    break;
                }
            }
            let mut acc = DeepCryptoExpr::LetBind(y.clone(), Box::new(rhs2), Box::new(cur));
            for (x, d) in floated.into_iter().rev() {
                acc = DeepCryptoExpr::Sample(x, d, Box::new(acc));
            }
            acc
        }
        DeepCryptoExpr::App(f, args) if f == "effect_bind" && args.len() == 3 => {
            let rhs2 = float_independent_samples_outward(&args[1]);
            let body2 = float_independent_samples_outward(&args[2]);
            if let DeepCryptoExpr::Var(y) = &args[0] {
                let mut floated = Vec::new();
                let mut cur = body2;
                while let DeepCryptoExpr::Sample(x, d, inner) = cur {
                    if x != *y && !rhs2.has_free_var(&x) && !dist_has_free_var(&d, y) {
                        floated.push((x, d));
                        cur = *inner;
                    } else {
                        cur = DeepCryptoExpr::Sample(x, d, inner);
                        break;
                    }
                }
                let mut acc = DeepCryptoExpr::App(
                    f.clone(),
                    vec![args[0].clone(), rhs2, cur],
                );
                for (x, d) in floated.into_iter().rev() {
                    acc = DeepCryptoExpr::Sample(x, d, Box::new(acc));
                }
                return acc;
            }
            DeepCryptoExpr::App(f.clone(), vec![args[0].clone(), rhs2, body2])
        }
        DeepCryptoExpr::UnOp(op, e) => {
            DeepCryptoExpr::UnOp(*op, Box::new(float_independent_samples_outward(e)))
        }
        DeepCryptoExpr::BinOp(op, l, r) => DeepCryptoExpr::BinOp(
            *op,
            Box::new(float_independent_samples_outward(l)),
            Box::new(float_independent_samples_outward(r)),
        ),
        DeepCryptoExpr::App(f, args) => DeepCryptoExpr::App(
            f.clone(),
            args.iter()
                .map(float_independent_samples_outward)
                .collect(),
        ),
        atom => atom.clone(),
    }
}

fn record_first_uses(
    expr: &DeepCryptoExpr,
    pos: &mut usize,
    first_use: &mut BTreeMap<String, usize>,
) {
    match expr {
        DeepCryptoExpr::Var(v) => {
            first_use.entry(v.clone()).or_insert(*pos);
            *pos += 1;
        }
        DeepCryptoExpr::Const(_) => {
            *pos += 1;
        }
        DeepCryptoExpr::UnOp(_, e) => record_first_uses(e, pos, first_use),
        DeepCryptoExpr::BinOp(_, l, r) => {
            record_first_uses(l, pos, first_use);
            record_first_uses(r, pos, first_use);
        }
        DeepCryptoExpr::LetBind(x, r, b) => {
            record_first_uses(r, pos, first_use);
            let saved = first_use.remove(x);
            record_first_uses(b, pos, first_use);
            if let Some(prev) = saved {
                first_use.insert(x.clone(), prev);
            } else {
                first_use.remove(x);
            }
        }
        DeepCryptoExpr::Sample(x, d, b) => {
            for v in dist_free_vars(d) {
                first_use.entry(v).or_insert(*pos);
                *pos += 1;
            }
            let saved = first_use.remove(x);
            record_first_uses(b, pos, first_use);
            if let Some(prev) = saved {
                first_use.insert(x.clone(), prev);
            } else {
                first_use.remove(x);
            }
        }
        DeepCryptoExpr::App(f, args) if f == "effect_bind" && args.len() == 3 => {
            record_first_uses(&args[1], pos, first_use);
            if let DeepCryptoExpr::Var(x) = &args[0] {
                let saved = first_use.remove(x);
                record_first_uses(&args[2], pos, first_use);
                if let Some(prev) = saved {
                    first_use.insert(x.clone(), prev);
                } else {
                    first_use.remove(x);
                }
            } else {
                record_first_uses(&args[2], pos, first_use);
            }
        }
        DeepCryptoExpr::App(_, args) => {
            for a in args {
                record_first_uses(a, pos, first_use);
            }
        }
    }
}

fn canonicalize_independent_sample_order(expr: &DeepCryptoExpr) -> DeepCryptoExpr {
    let floated = float_independent_samples_outward(expr);
    let mut samples: Vec<(String, String)> = Vec::new();
    let mut cur = floated;
    let mut seen_names = BTreeSet::new();
    while let DeepCryptoExpr::Sample(x, d, inner) = cur {
        // Stop peeling on shadowed duplicate binder names so scoping stays exact.
        if !seen_names.insert(x.clone()) {
            cur = DeepCryptoExpr::Sample(x, d, inner);
            break;
        }
        samples.push((x, d));
        cur = *inner;
    }
    if samples.len() >= 2 {
        let mut pos = 0usize;
        let mut first_use = BTreeMap::new();
        record_first_uses(&cur, &mut pos, &mut first_use);
        // DS:EXT-GW5-210: Dependency-respecting insertion sort! NEVER commute a sample whose
        // distribution references an earlier sample's binder (`dist_has_free_var(d2, x1)`).
        for i in 1..samples.len() {
            let mut j = i;
            while j > 0 {
                let (ref x1, ref d1) = samples[j - 1];
                let (ref x2, ref d2) = samples[j];
                if x1 == x2 || dist_has_free_var(d2, x1) {
                    break;
                }
                let p1 = first_use.get(x1).copied().unwrap_or(usize::MAX);
                let p2 = first_use.get(x2).copied().unwrap_or(usize::MAX);
                if (p2, d2.as_str()) < (p1, d1.as_str()) {
                    samples.swap(j - 1, j);
                    j -= 1;
                } else {
                    break;
                }
            }
        }
    }
    let mut acc = cur;
    for (x, d) in samples.into_iter().rev() {
        acc = DeepCryptoExpr::Sample(x, d, Box::new(acc));
    }
    acc
}

pub(super) fn canonical_binder_pair(e1: &DeepCryptoExpr, e2: &DeepCryptoExpr) -> (DeepCryptoExpr, DeepCryptoExpr) {
    let e1 = canonicalize_independent_sample_order(e1);
    let e2 = canonicalize_independent_sample_order(e2);
    let mut used = BTreeSet::new();
    collect_expr_names(&e1, &mut used);
    collect_expr_names(&e2, &mut used);
    let mut n1 = 0usize;
    let mut n2 = 0usize;
    (
        canonical_binders_rec(&e1, &mut n1, &used),
        canonical_binders_rec(&e2, &mut n2, &used),
    )
}

fn collect_expr_names(expr: &DeepCryptoExpr, out: &mut BTreeSet<String>) {
    match expr {
        DeepCryptoExpr::Var(v) => {
            out.insert(v.clone());
        }
        DeepCryptoExpr::Const(_) => {}
        DeepCryptoExpr::UnOp(_, e) => collect_expr_names(e, out),
        DeepCryptoExpr::BinOp(_, l, r) => {
            collect_expr_names(l, out);
            collect_expr_names(r, out);
        }
        DeepCryptoExpr::LetBind(x, r, b) => {
            out.insert(x.clone());
            collect_expr_names(r, out);
            collect_expr_names(b, out);
        }
        DeepCryptoExpr::Sample(x, d, b) => {
            out.insert(x.clone());
            out.extend(dist_free_vars(d));
            collect_expr_names(b, out);
        }
        DeepCryptoExpr::App(_, args) => {
            for a in args {
                collect_expr_names(a, out);
            }
        }
    }
}

fn is_generated_binder(name: &str) -> bool {
    let base = name.split('$').next().unwrap_or(name);
    base.len() > 2 && base.starts_with("_v") && base[2..].bytes().all(|b| b.is_ascii_digit())
}

fn fresh_canonical_binder(old: &str, counter: &mut usize, used: &BTreeSet<String>) -> String {
    let suffix = old.rfind("$t$").map(|i| &old[i..]).unwrap_or("");
    loop {
        let cand = format!("_c{}{}", *counter, suffix);
        *counter += 1;
        if !used.contains(&cand) {
            return cand;
        }
    }
}

fn canonical_binders_rec(
    expr: &DeepCryptoExpr,
    counter: &mut usize,
    used: &BTreeSet<String>,
) -> DeepCryptoExpr {
    match expr {
        DeepCryptoExpr::Var(_) | DeepCryptoExpr::Const(_) => expr.clone(),
        DeepCryptoExpr::UnOp(op, e) => {
            DeepCryptoExpr::UnOp(*op, Box::new(canonical_binders_rec(e, counter, used)))
        }
        DeepCryptoExpr::BinOp(op, l, r) => {
            let l2 = canonical_binders_rec(l, counter, used);
            let r2 = canonical_binders_rec(r, counter, used);
            DeepCryptoExpr::BinOp(*op, Box::new(l2), Box::new(r2))
        }
        DeepCryptoExpr::Sample(x, d, b) => {
            if is_generated_binder(x) {
                let nx = fresh_canonical_binder(x, counter, used);
                let b2 = b.subst_var(x, &DeepCryptoExpr::Var(nx.clone()));
                DeepCryptoExpr::Sample(nx, d.clone(), Box::new(canonical_binders_rec(&b2, counter, used)))
            } else {
                DeepCryptoExpr::Sample(x.clone(), d.clone(), Box::new(canonical_binders_rec(b, counter, used)))
            }
        }
        DeepCryptoExpr::LetBind(x, r, b) => {
            let r2 = canonical_binders_rec(r, counter, used);
            if is_generated_binder(x) {
                let nx = fresh_canonical_binder(x, counter, used);
                let b2 = b.subst_var(x, &DeepCryptoExpr::Var(nx.clone()));
                DeepCryptoExpr::LetBind(nx, Box::new(r2), Box::new(canonical_binders_rec(&b2, counter, used)))
            } else {
                DeepCryptoExpr::LetBind(x.clone(), Box::new(r2), Box::new(canonical_binders_rec(b, counter, used)))
            }
        }
        DeepCryptoExpr::App(f, args) => {
            if f == "effect_bind" && args.len() == 3 {
                if let DeepCryptoExpr::Var(x) = &args[0] {
                    let rhs = canonical_binders_rec(&args[1], counter, used);
                    if is_generated_binder(x) {
                        let nx = fresh_canonical_binder(x, counter, used);
                        let body = args[2].subst_var(x, &DeepCryptoExpr::Var(nx.clone()));
                        return DeepCryptoExpr::App(
                            f.clone(),
                            vec![DeepCryptoExpr::Var(nx), rhs, canonical_binders_rec(&body, counter, used)],
                        );
                    }
                    return DeepCryptoExpr::App(
                        f.clone(),
                        vec![args[0].clone(), rhs, canonical_binders_rec(&args[2], counter, used)],
                    );
                }
            }
            DeepCryptoExpr::App(
                f.clone(),
                args.iter().map(|a| canonical_binders_rec(a, counter, used)).collect(),
            )
        }
    }
}

