use crate::lang::{parse_expr, root_id, subtree_free_vars, subtree_var_counts, CryptoLang};
use crate::types::EquivOutcome;
use egg::{Id, Language, RecExpr, Symbol};
use std::collections::BTreeMap;

/// Detect classic unsound rewrite attempts so callers receive sharp `SideConditionRejected` diagnostics.
pub(super) fn detect_side_condition_violation(
    lhs: &RecExpr<CryptoLang>,
    rhs: &RecExpr<CryptoLang>,
) -> Option<EquivOutcome> {
    let lr = root_id(lhs);
    let rr = root_id(rhs);

    // Two-Time Pad / key reuse under `sample`.
    if let CryptoLang::Sample([lv, ld, lb]) = &lhs[lr] {
        if let (CryptoLang::Symbol(k), CryptoLang::Uniform | CryptoLang::UniformZq) =
            (&lhs[*lv], &lhs[*ld])
        {
            let counts = subtree_var_counts(lhs, *lb);
            let k_count = counts.get(k).copied().unwrap_or(0);
            if k_count >= 2 {
                // Distinguish self-canceling `(xor k k)` vs multi-use Two-Time Pad.
                if matches!(rhs[rr], CryptoLang::Sample(_))
                    && matches!(lhs[*lb], CryptoLang::Xor([a, b]) if lhs[a] == CryptoLang::Symbol(*k) && lhs[b] == CryptoLang::Symbol(*k))
                {
                    return Some(EquivOutcome::SideConditionRejected {
                        rule_id: "rw_otp_mask_elim".to_string(),
                        code: "E_REWRITE_SELF_DEP".to_string(),
                        reason: format!(
                            "variable '{k}' is self-dependent in body (appears {k_count} times); cannot eliminate OTP mask"
                        ),
                    });
                }
                if matches!(rhs[rr], CryptoLang::Sample(_)) {
                    return Some(EquivOutcome::SideConditionRejected {
                        rule_id: "rw_otp_mask_elim".to_string(),
                        code: "E_REWRITE_KEY_REUSE".to_string(),
                        reason: format!(
                            "key '{k}' is reused {k_count} times in sample body (Two-Time Pad violation)"
                        ),
                    });
                }
            }
        }
    }

    // Dependent `sample_commute`: `(sample a da (sample b db body))` where `a` is free in `db`.
    if let CryptoLang::Sample([av, da, inner]) = &lhs[lr] {
        if let CryptoLang::Sample([bv, db, _body]) = &lhs[*inner] {
            if let (CryptoLang::Symbol(sa), CryptoLang::Symbol(sb)) = (&lhs[*av], &lhs[*bv]) {
                let db_fv = subtree_free_vars(lhs, *db);
                let da_fv = subtree_free_vars(lhs, *da);
                if sa == sb || db_fv.contains(sa) || da_fv.contains(sb) {
                    if let CryptoLang::Sample([rbv, _, _]) = &rhs[rr] {
                        if rhs[*rbv] == CryptoLang::Symbol(*sb) {
                            return Some(EquivOutcome::SideConditionRejected {
                                rule_id: "rw_sample_commute".to_string(),
                                code: "E_REWRITE_DEPENDENT_SAMPLE".to_string(),
                                reason: format!(
                                    "samples '{sa}' and '{sb}' are dependent or shadowed and cannot commute"
                                ),
                            });
                        }
                    }
                }
            }
        }
    }

    None
}

/// Explicitly check whether two ROM domain tags are distinct (disjoint domain separation).
pub fn check_domain_split(t1: &str, t2: &str) -> Result<(), String> {
    let a = t1.trim();
    let b = t2.trim();
    if a.is_empty() || b.is_empty() {
        return Err("E_REWRITE_DOMAIN_COLLISION: domain tag must be non-empty".to_string());
    }
    if a == b {
        return Err(format!(
            "E_REWRITE_DOMAIN_COLLISION: domain tags '{a}' and '{b}' collide; rw_ro_domain_split requires t1 != t2"
        ));
    }
    Ok(())
}

/// Check that a secret variable `secret_var` does NOT escape in `reduction_ctx`.
/// A secret variable is permitted only inside a shadowing `sample` binding or inside the
/// algebraic exponent of `(gexp <base> <exp>)` where `<base>` does not contain `secret_var`.
pub fn check_secret_escape(secret_var: &str, reduction_ctx: &str) -> Result<(), String> {
    let expr = parse_expr(reduction_ctx)?;
    let target = Symbol::from(secret_var.trim());
    let mut bound = BTreeMap::<Symbol, usize>::new();
    let mut escaped = false;
    check_escape_rec(&expr, root_id(&expr), target, false, &mut bound, &mut escaped);
    if escaped {
        return Err(format!(
            "E_PROVER_SECRET_ESCAPE: secret '{secret_var}' escapes unmasked in reduction context '{reduction_ctx}'"
        ));
    }
    Ok(())
}

fn check_escape_rec(
    expr: &RecExpr<CryptoLang>,
    id: Id,
    target: Symbol,
    in_hidden_exp: bool,
    bound: &mut BTreeMap<Symbol, usize>,
    escaped: &mut bool,
) {
    if *escaped {
        return;
    }
    match &expr[id] {
        CryptoLang::Symbol(sym) => {
            if *sym == target && bound.get(sym).copied().unwrap_or(0) == 0 && !in_hidden_exp {
                *escaped = true;
            }
        }
        CryptoLang::GExp([base, exp]) => {
            // Base must never leak the secret.
            check_escape_rec(expr, *base, target, false, bound, escaped);
            // Exponent hides `target` inside algebraic group exponentiation.
            check_escape_rec(expr, *exp, target, true, bound, escaped);
        }
        // Only pure algebraic exponent ops preserve `in_hidden_exp`.
        CryptoLang::Add([a, b])
        | CryptoLang::Sub([a, b])
        | CryptoLang::Mul([a, b])
        | CryptoLang::Mod([a, b]) => {
            check_escape_rec(expr, *a, target, in_hidden_exp, bound, escaped);
            check_escape_rec(expr, *b, target, in_hidden_exp, bound, escaped);
        }
        CryptoLang::Neg(a) | CryptoLang::Inv(a) => {
            check_escape_rec(expr, *a, target, in_hidden_exp, bound, escaped);
        }
        CryptoLang::Sample([var, dist, body]) => {
            // Distribution is evaluated outside the binder scope.
            check_escape_rec(expr, *dist, target, false, bound, escaped);
            if let CryptoLang::Symbol(binder) = expr[*var] {
                *bound.entry(binder).or_insert(0) += 1;
                check_escape_rec(expr, *body, target, false, bound, escaped);
                if let Some(c) = bound.get_mut(&binder) {
                    *c -= 1;
                    if *c == 0 {
                        bound.remove(&binder);
                    }
                }
            } else {
                check_escape_rec(expr, *body, target, false, bound, escaped);
            }
        }
        other => {
            // Pair, RO, XOR, AND, OR, GMul, etc. never hide raw secrets.
            for child in other.children() {
                check_escape_rec(expr, *child, target, false, bound, escaped);
            }
        }
    }
}
