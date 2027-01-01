//! Domain predicates, finite enumeration, exhaustive checking, and expression domain inference.

use super::eval::{eval_c_method_checked, eval_c_pre_checked};
use super::types::{
    CCScheme, CDomain, CExpr, CVal, CORRECT_MAX_EXHAUSTIVE, MAX_CORRECT_LIST_LEN,
    MAX_EXHAUSTIVE_LIST_LEN,
};
use num_bigint::BigUint;

pub(super) fn domain_nat_only(d: &CDomain) -> bool {
    matches!(d, CDomain::Nat(b) if *b > 0) || matches!(d, CDomain::AnyNat)
}
pub(super) fn domain_nat_below(q: u64, d: &CDomain) -> bool {
    matches!(d, CDomain::Nat(bound) if *bound > 0 && *bound <= q)
}
pub(super) fn domain_is_list_nat(d: &CDomain) -> bool {
    matches!(d, CDomain::ListOf(elem, _) if domain_nat_only(elem))
}
pub(super) fn domain_list_below(q: u64, d: &CDomain) -> bool {
    match d {
        CDomain::ListOf(elem, _) => domain_nat_below(q, elem),
        _ => false,
    }
}

/// Strictly rejects empty domains (`Nat(0)`, or pairs/lists of empty domains)
/// across ALL proof modes (`Exhaustive`, `Algebraic`, `Derived`), matching `CoreV3Correct.lean` (`RT-W1-6`).
pub(super) fn domain_non_empty(d: &CDomain) -> bool {
    match d {
        CDomain::Nat(0) => false,
        CDomain::Nat(_) | CDomain::Bool | CDomain::AnyNat => true,
        CDomain::Pair(a, b) => domain_non_empty(a) && domain_non_empty(b),
        CDomain::ListOf(elem, Some(0)) => domain_non_empty(elem),
        CDomain::ListOf(elem, Some(n)) => *n <= MAX_CORRECT_LIST_LEN && domain_non_empty(elem),
        CDomain::ListOf(elem, None) => domain_non_empty(elem),
    }
}

fn list_cartesian(vals: &[CVal], n: u64) -> Option<Vec<Vec<CVal>>> {
    // AUD-COR-42 / RT3-2-3: Fail closed (`None`) instead of returning empty `Vec` when
    // `n > MAX_EXHAUSTIVE_LIST_LEN` or when the element domain is empty (exact Lean parity).
    if vals.is_empty() || n > MAX_EXHAUSTIVE_LIST_LEN {
        return None;
    }
    let mut acc = vec![Vec::new()];
    for _ in 0..n {
        let next_len = (acc.len() as u128).checked_mul(vals.len() as u128)?;
        if next_len > CORRECT_MAX_EXHAUSTIVE {
            return None;
        }
        let mut next = Vec::with_capacity(next_len as usize);
        for tail in &acc {
            for x in vals {
                let mut row = Vec::with_capacity(tail.len() + 1);
                row.push(x.clone());
                row.extend(tail.iter().cloned());
                next.push(row);
            }
        }
        acc = next;
    }
    Some(acc)
}

fn finite_values(d: &CDomain) -> Option<Vec<CVal>> {
    match d {
        // R2-LEAN-06: Reject empty domain `CDomain::Nat(0)`.
        CDomain::Nat(0) => None,
        CDomain::Nat(bound) => Some((0..*bound).map(|n| CVal::Nat(BigUint::from(n))).collect()),
        CDomain::Bool => Some(vec![CVal::Bool(false), CVal::Bool(true)]),
        CDomain::Pair(a, b) => {
            let xs = finite_values(a)?;
            let ys = finite_values(b)?;
            let prod = (xs.len() as u128).checked_mul(ys.len() as u128)?;
            if prod > CORRECT_MAX_EXHAUSTIVE {
                return None;
            }
            let mut out = Vec::with_capacity(prod as usize);
            for x in xs {
                for y in &ys {
                    out.push(CVal::Pair(Box::new(x.clone()), Box::new(y.clone())));
                }
            }
            Some(out)
        }
        CDomain::ListOf(elem, Some(n)) => {
            if *n > MAX_EXHAUSTIVE_LIST_LEN {
                return None;
            }
            let xs = finite_values(elem)?;
            let rows = list_cartesian(&xs, *n)?;
            Some(rows.into_iter().map(CVal::List).collect())
        }
        CDomain::ListOf(_, None) | CDomain::AnyNat => None,
    }
}

fn domain_size_capped(cap: u128, d: &CDomain) -> Option<u128> {
    match d {
        // R2-LEAN-06: Reject empty domain `CDomain::Nat(0)`.
        CDomain::Nat(0) => None,
        CDomain::Nat(bound) => {
            let b = *bound as u128;
            if b <= cap { Some(b) } else { None }
        }
        CDomain::Bool => {
            if 2 <= cap { Some(2) } else { None }
        }
        CDomain::Pair(a, b) => {
            let sa = domain_size_capped(cap, a)?;
            let sb = domain_size_capped(cap, b)?;
            let p = sa.checked_mul(sb)?;
            if p <= cap { Some(p) } else { None }
        }
        CDomain::ListOf(elem, Some(n)) => {
            // AUD-COR-42 / AUD-COR-44 / RT3-2-3: Enforce uniform Lean-safe exhaustive list-length cap
            // (`MAX_EXHAUSTIVE_LIST_LEN = 64`) and handle `se == 1` in O(1), matching `CoreV3Correct.lean` 1-to-1.
            if *n > MAX_EXHAUSTIVE_LIST_LEN {
                return None;
            }
            let se = domain_size_capped(cap, elem)?;
            if se == 0 {
                return None;
            }
            if se == 1 {
                return if 1 <= cap { Some(1) } else { None };
            }
            let mut p = 1u128;
            for _ in 0..*n {
                p = p.checked_mul(se)?;
                if p > cap {
                    return None;
                }
            }
            if p <= cap { Some(p) } else { None }
        }
        CDomain::ListOf(_, None) | CDomain::AnyNat => None,
    }
}

/// Decidable domain membership check mirroring `CoreV3Correct.lean::domainHoldsBool` (`W1-P2-04`).
fn domain_holds_bool(d: &CDomain, v: &CVal) -> bool {
    match (d, v) {
        (CDomain::Nat(bound), CVal::Nat(n)) => n < &BigUint::from(*bound),
        (CDomain::Bool, CVal::Bool(_)) => true,
        (CDomain::Pair(a, b), CVal::Pair(x, y)) => domain_holds_bool(a, x) && domain_holds_bool(b, y),
        (CDomain::ListOf(elem, None), CVal::List(xs)) => {
            xs.iter().all(|x| domain_holds_bool(elem, x))
        }
        (CDomain::ListOf(elem, Some(n)), CVal::List(xs)) => {
            (xs.len() as u64) == *n && xs.iter().all(|x| domain_holds_bool(elem, x))
        }
        (CDomain::AnyNat, CVal::Nat(_)) => true,
        _ => false,
    }
}

/// Returns `true` iff `expr` contains a `Shl` or `Shr` node, mirroring
/// `CoreV3Correct.lean::exprHasShift` (`W1-P2-04`).
fn expr_has_shift(expr: &CExpr) -> bool {
    match expr {
        CExpr::Shl(_, _) | CExpr::Shr(_, _) => true,
        CExpr::Pair(a, b)
        | CExpr::ListCons(a, b)
        | CExpr::Index(a, b)
        | CExpr::Add(a, b)
        | CExpr::Sub(a, b)
        | CExpr::Mul(a, b)
        | CExpr::Mod(a, b)
        | CExpr::Xor(a, b)
        | CExpr::BitAnd(a, b)
        | CExpr::BitOr(a, b)
        | CExpr::Eq(a, b)
        | CExpr::Lt(a, b)
        | CExpr::Le(a, b)
        | CExpr::BAnd(a, b)
        | CExpr::BOr(a, b)
        | CExpr::ModAdd(a, b, _)
        | CExpr::ModSub(a, b, _) => expr_has_shift(a) || expr_has_shift(b),
        CExpr::RotList { list, amount, .. } => expr_has_shift(list) || expr_has_shift(amount),
        CExpr::Fst(e)
        | CExpr::Snd(e)
        | CExpr::Len(e)
        | CExpr::BNot(e)
        | CExpr::ReverseList(e) => expr_has_shift(e),
        CExpr::MapList { list, body, .. } | CExpr::MapRange { bound: list, body, .. } => {
            expr_has_shift(list) || expr_has_shift(body)
        }
        CExpr::LetIn { value, body, .. } => expr_has_shift(value) || expr_has_shift(body),
        CExpr::ZipMap {
            list_a,
            list_b,
            body,
            ..
        } => expr_has_shift(list_a) || expr_has_shift(list_b) || expr_has_shift(body),
        CExpr::Ite(c, t, f) => expr_has_shift(c) || expr_has_shift(t) || expr_has_shift(f),
        CExpr::Var(_)
        | CExpr::NatLit(_)
        | CExpr::BoolLit(_)
        | CExpr::ListNil
        | CExpr::NatList(_)
        | CExpr::Err => false,
    }
}

fn check_pair_exhaustive(s: &CCScheme, k: &CVal, m: &CVal) -> bool {
    // DEEP-KRN-11 / W1-P2-02 / W1-P2-03 / W1-P2-04:
    // - A failing precondition or resource-limit error MUST reject verification.
    // - If `encrypt.body` uses bit-shifts, ciphertext `c` MUST stay within `msg_domain`
    //   (1-to-1 mirror of `CoreV3Correct.lean::checkPairExhaustive`).
    let Ok(true) = eval_c_pre_checked(&s.encrypt, &[m.clone(), k.clone()]) else {
        return false;
    };
    match eval_c_method_checked(&s.encrypt, &[m.clone(), k.clone()]) {
        Err(_) | Ok(CVal::Err) => false,
        Ok(c) => {
            if expr_has_shift(&s.encrypt.body) && !domain_holds_bool(&s.msg_domain, &c) {
                return false;
            }
            let Ok(true) = eval_c_pre_checked(&s.decrypt, &[c.clone(), k.clone()]) else {
                return false;
            };
            match eval_c_method_checked(&s.decrypt, &[c, k.clone()]) {
                Err(_) | Ok(CVal::Err) => false,
                Ok(out) => out == *m,
            }
        }
    }
}

pub fn correct_domains_within_exhaustive_budget(s: &CCScheme) -> bool {
    let (Some(sk), Some(sm)) = (
        domain_size_capped(CORRECT_MAX_EXHAUSTIVE, &s.key_domain),
        domain_size_capped(CORRECT_MAX_EXHAUSTIVE, &s.msg_domain),
    ) else {
        return false;
    };
    sk > 0 && sm > 0 && sk.saturating_mul(sm) <= CORRECT_MAX_EXHAUSTIVE
}

pub(super) fn exhaustive_check(s: &CCScheme) -> bool {
    let (Some(sk), Some(sm)) = (
        domain_size_capped(CORRECT_MAX_EXHAUSTIVE, &s.key_domain),
        domain_size_capped(CORRECT_MAX_EXHAUSTIVE, &s.msg_domain),
    ) else {
        return false;
    };
    if sk == 0 || sm == 0 || sk.saturating_mul(sm) > CORRECT_MAX_EXHAUSTIVE {
        return false;
    }
    let (Some(ks), Some(ms)) = (finite_values(&s.key_domain), finite_values(&s.msg_domain))
    else {
        return false;
    };
    if ks.is_empty() || ms.is_empty() {
        return false;
    }
    ks.iter()
        .all(|k| ms.iter().all(|m| check_pair_exhaustive(s, k, m)))
}

fn is_pow2_exp(mut b: u64) -> Option<u32> {
    if b == 0 {
        return None;
    }
    let mut e = 0u32;
    while b > 1 {
        if b % 2 != 0 {
            return None;
        }
        b /= 2;
        e += 1;
    }
    Some(e)
}

pub(super) fn same_pow2_domain(a: &CDomain, b: &CDomain) -> Option<CDomain> {
    match (a, b) {
        (CDomain::Nat(x), CDomain::Nat(y))
            if x == y && is_pow2_exp(*x).is_some() =>
        {
            Some(CDomain::Nat(*x))
        }
        (CDomain::AnyNat, CDomain::AnyNat) => Some(CDomain::AnyNat),
        _ => None,
    }
}

fn env_lookup<'a>(env: &'a [(String, CDomain)], name: &str) -> Option<&'a CDomain> {
    env.iter().find(|(n, _)| n == name).map(|(_, d)| d)
}

pub(super) fn expr_domain(env: &[(String, CDomain)], expr: &CExpr) -> Option<CDomain> {
    match expr {
        CExpr::Var(n) => env_lookup(env, n).cloned(),
        CExpr::NatLit(_) => Some(CDomain::AnyNat),
        CExpr::BoolLit(_) => Some(CDomain::Bool),
        CExpr::Pair(a, b) => Some(CDomain::Pair(
            Box::new(expr_domain(env, a)?),
            Box::new(expr_domain(env, b)?),
        )),
        CExpr::Fst(a) => match expr_domain(env, a)? {
            CDomain::Pair(x, _) => Some(*x),
            _ => None,
        },
        CExpr::Snd(a) => match expr_domain(env, a)? {
            CDomain::Pair(_, y) => Some(*y),
            _ => None,
        },
        CExpr::ListNil => Some(CDomain::ListOf(Box::new(CDomain::AnyNat), Some(0))),
        CExpr::ListCons(h, t) => {
            let dh = expr_domain(env, h)?;
            let dt = expr_domain(env, t)?;
            if !domain_nat_only(&dh) {
                return None;
            }
            match dt {
                CDomain::ListOf(elem, Some(n)) if domain_nat_only(&elem) => {
                    Some(CDomain::ListOf(Box::new(CDomain::AnyNat), Some(n + 1)))
                }
                _ => None,
            }
        }
        CExpr::Len(e) => match expr_domain(env, e)? {
            CDomain::ListOf(_, _) => Some(CDomain::AnyNat),
            _ => None,
        },
        CExpr::Index(base, idx) => {
            let base_dom = expr_domain(env, base)?;
            match base_dom {
                CDomain::ListOf(elem, Some(len)) => match idx.as_ref() {
                    CExpr::NatLit(i) if *i < len => Some(*elem),
                    CExpr::Var(n) => match env_lookup(env, n)? {
                        CDomain::Nat(bound) if *bound <= len => Some(*elem),
                        _ => None,
                    },
                    _ => None,
                },
                _ => None,
            }
        }
        CExpr::Add(a, b)
        | CExpr::Sub(a, b)
        | CExpr::Mul(a, b)
        | CExpr::Xor(a, b)
        | CExpr::BitAnd(a, b)
        | CExpr::BitOr(a, b)
        | CExpr::Shl(a, b)
        | CExpr::Shr(a, b) => {
            let da = expr_domain(env, a)?;
            let db = expr_domain(env, b)?;
            if domain_nat_only(&da) && domain_nat_only(&db) {
                Some(CDomain::AnyNat)
            } else {
                None
            }
        }
        CExpr::Mod(a, b) => {
            let da = expr_domain(env, a)?;
            let q = match b.as_ref() {
                CExpr::NatLit(q) if *q > 0 => *q,
                _ => return None,
            };
            if domain_nat_only(&da) {
                Some(CDomain::Nat(q))
            } else {
                None
            }
        }
        CExpr::ModAdd(a, b, q) | CExpr::ModSub(a, b, q) => {
            if *q == 0 {
                return None;
            }
            let da = expr_domain(env, a)?;
            let db = expr_domain(env, b)?;
            if domain_nat_only(&da) && domain_nat_only(&db) {
                Some(CDomain::Nat(*q))
            } else {
                None
            }
        }
        CExpr::Eq(a, b) => {
            let _ = (expr_domain(env, a)?, expr_domain(env, b)?);
            Some(CDomain::Bool)
        }
        CExpr::Lt(a, b) | CExpr::Le(a, b) => {
            let da = expr_domain(env, a)?;
            let db = expr_domain(env, b)?;
            if domain_nat_only(&da) && domain_nat_only(&db) {
                Some(CDomain::Bool)
            } else {
                None
            }
        }
        CExpr::Ite(c, t, f) => {
            if !matches!(expr_domain(env, c)?, CDomain::Bool) {
                return None;
            }
            let dt = expr_domain(env, t)?;
            let df = expr_domain(env, f)?;
            if dt == df {
                Some(dt)
            } else {
                None
            }
        }
        CExpr::LetIn { name, value, body } => {
            let dv = expr_domain(env, value)?;
            let mut env2 = env.to_vec();
            env2.insert(0, (name.clone(), dv));
            expr_domain(&env2, body)
        }
        _ => None,
    }
}
