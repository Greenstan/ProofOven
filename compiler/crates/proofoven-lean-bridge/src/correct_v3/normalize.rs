//! Canonical modular-arithmetic normalization helpers for `CExpr`.

use proofoven_certcheck::core_v3_correct::CExpr;

fn is_nat_lit(expr: &CExpr, q: u64) -> bool {
    matches!(expr, CExpr::NatLit(n) if *n == q)
}

pub(super) fn strip_mod_q(expr: CExpr, q: u64) -> CExpr {
    match expr {
        CExpr::Mod(inner, b) if is_nat_lit(&b, q) => strip_mod_q(*inner, q),
        other => other,
    }
}

fn expr_sort_key(e: &CExpr) -> String {
    match e {
        CExpr::Var(s) => s.clone(),
        CExpr::NatLit(n) => format!("~{n:020}"),
        _ => format!("{e:?}"),
    }
}

pub(super) fn sort_pair(a: CExpr, b: CExpr) -> (CExpr, CExpr) {
    if expr_sort_key(&a) <= expr_sort_key(&b) {
        (a, b)
    } else {
        (b, a)
    }
}

pub(super) fn normalize_mod(lhs: CExpr, q: u64) -> CExpr {
    match lhs {
        CExpr::Sub(x, y) => match *x {
            CExpr::Add(a, b) => {
                if is_nat_lit(&a, q) {
                    CExpr::ModSub(
                        Box::new(strip_mod_q(*b, q)),
                        Box::new(strip_mod_q(*y, q)),
                        q,
                    )
                } else if is_nat_lit(&b, q) {
                    CExpr::ModSub(
                        Box::new(strip_mod_q(*a, q)),
                        Box::new(strip_mod_q(*y, q)),
                        q,
                    )
                } else {
                    CExpr::Mod(
                        Box::new(CExpr::Sub(
                            Box::new(CExpr::Add(a, b)),
                            Box::new(*y),
                        )),
                        Box::new(CExpr::NatLit(q)),
                    )
                }
            }
            other => CExpr::Mod(
                Box::new(CExpr::Sub(Box::new(other), y)),
                Box::new(CExpr::NatLit(q)),
            ),
        },
        CExpr::Add(a, b) => {
            if let CExpr::Sub(ref qa, ref kb) = *a
                && is_nat_lit(qa, q)
            {
                return CExpr::ModSub(
                    Box::new(strip_mod_q(*b, q)),
                    Box::new(strip_mod_q((**kb).clone(), q)),
                    q,
                );
            }
            if let CExpr::Sub(ref qb, ref ka) = *b
                && is_nat_lit(qb, q)
            {
                return CExpr::ModSub(
                    Box::new(strip_mod_q(*a, q)),
                    Box::new(strip_mod_q((**ka).clone(), q)),
                    q,
                );
            }
            // `(ModSub(x, y, q) + q) % q` and `(q + ModSub(x, y, q)) % q` simplify to `ModSub(x, y, q)`.
            if let CExpr::ModSub(ref x, ref y, mq) = *a
                && mq == q
                && is_nat_lit(&b, q)
            {
                return CExpr::ModSub(
                    Box::new(strip_mod_q((**x).clone(), q)),
                    Box::new(strip_mod_q((**y).clone(), q)),
                    q,
                );
            }
            if let CExpr::ModSub(ref x, ref y, mq) = *b
                && mq == q
                && is_nat_lit(&a, q)
            {
                return CExpr::ModSub(
                    Box::new(strip_mod_q((**x).clone(), q)),
                    Box::new(strip_mod_q((**y).clone(), q)),
                    q,
                );
            }
            // `(x - y + q) % q` and `(q + (x - y)) % q` are modular subtraction
            // (`x` and `y` are ring elements; the explicit `+ q` keeps `x - y`
            // non-negative before the outer reduction).
            if let CExpr::Sub(ref x, ref y) = *a
                && is_nat_lit(&b, q)
            {
                return CExpr::ModSub(
                    Box::new(strip_mod_q((**x).clone(), q)),
                    Box::new(strip_mod_q((**y).clone(), q)),
                    q,
                );
            }
            if let CExpr::Sub(ref x, ref y) = *b
                && is_nat_lit(&a, q)
            {
                return CExpr::ModSub(
                    Box::new(strip_mod_q((**x).clone(), q)),
                    Box::new(strip_mod_q((**y).clone(), q)),
                    q,
                );
            }
            let (sa, sb) = sort_pair(strip_mod_q(*a, q), strip_mod_q(*b, q));
            CExpr::ModAdd(Box::new(sa), Box::new(sb), q)
        }
        other => CExpr::Mod(Box::new(other), Box::new(CExpr::NatLit(q))),
    }
}
