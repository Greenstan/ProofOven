//! Derived rule replay, forward/inverse composition, and algebraic rewriting.

use super::domain::{domain_nat_below, domain_nat_only, expr_domain, same_pow2_domain};
use super::subst::{list_nats_expr, var};
use super::types::{CDomain, CExpr, DerivedRule};

fn sbox_valid(table: &[u64], inv_table: &[u64]) -> bool {
    if table.len() != inv_table.len() {
        return false;
    }
    if table.len() > 65_536 || inv_table.iter().any(|&w| w >= 65_536) {
        return false;
    }
    let n = table.len() as u64;
    for (i, &v) in table.iter().enumerate() {
        if v >= n {
            return false;
        }
        if inv_table.get(v as usize).copied() != Some(i as u64) {
            return false;
        }
    }
    true
}

fn perm_valid(perm: &[u64], inv: &[u64]) -> bool {
    if perm.len() != inv.len() {
        return false;
    }
    let n = perm.len() as u64;
    if perm.iter().any(|&x| x >= n) || inv.iter().any(|&x| x >= n) {
        return false;
    }
    for i in 0..perm.len() {
        let j = inv[i] as usize;
        if perm.get(j).copied() != Some(i as u64) {
            return false;
        }
    }
    true
}

fn check_derived_rule(
    key_domain: &CDomain,
    extra_env: &[(String, CDomain)],
    dom: &CDomain,
    rule: &DerivedRule,
) -> Option<CDomain> {
    let mut env = vec![("k".to_string(), key_domain.clone())];
    env.extend_from_slice(extra_env);
    match rule {
        DerivedRule::XorScalar { other } => {
            if !domain_nat_only(dom) {
                return None;
            }
            let od = expr_domain(&env, other)?;
            if !domain_nat_only(&od) {
                return None;
            }
            same_pow2_domain(dom, &od)
        }
        DerivedRule::XorList { other } => match dom {
            CDomain::ListOf(elem, Some(len)) => {
                let od = expr_domain(&env, other)?;
                match od {
                    CDomain::ListOf(oe, Some(olen)) if olen == *len => {
                        let out = same_pow2_domain(elem, &oe)?;
                        Some(CDomain::ListOf(Box::new(out), Some(*len)))
                    }
                    _ => None,
                }
            }
            _ => None,
        },
        DerivedRule::AddMod { q, other, .. } | DerivedRule::SubMod { q, other, .. } => {
            if *q == 0 || !domain_nat_below(*q, dom) {
                return None;
            }
            let od = expr_domain(&env, other)?;
            if !domain_nat_only(&od) {
                return None;
            }
            Some(CDomain::Nat(*q))
        }
        DerivedRule::MapList { inner } => match dom {
            CDomain::ListOf(elem, len) => {
                let out = check_derived_rule(key_domain, extra_env, elem, inner)?;
                Some(CDomain::ListOf(Box::new(out), *len))
            }
            _ => None,
        },
        DerivedRule::RotList { amount, .. } => {
            let ad = expr_domain(&env, amount)?;
            if !domain_nat_only(&ad) {
                return None;
            }
            match dom {
                CDomain::ListOf(_, _) => Some(dom.clone()),
                _ => None,
            }
        }
        DerivedRule::ReverseList => match dom {
            CDomain::ListOf(_, _) => Some(dom.clone()),
            _ => None,
        },
        DerivedRule::Permute { perm, inv } => {
            if !perm_valid(perm, inv) {
                return None;
            }
            match dom {
                CDomain::ListOf(elem, Some(len)) if *len == perm.len() as u64 => {
                    Some(CDomain::ListOf(elem.clone(), Some(*len)))
                }
                _ => None,
            }
        }
        DerivedRule::Sbox { table, inv_table } => {
            if !sbox_valid(table, inv_table) {
                return None;
            }
            match dom {
                CDomain::Nat(b) if *b == table.len() as u64 => Some(CDomain::Nat(*b)),
                _ => None,
            }
        }
        DerivedRule::Feistel { f } => match dom {
            CDomain::Pair(a, b) if domain_nat_only(a) && domain_nat_only(b) => {
                let mut fenv = env.clone();
                fenv.push(("__x".to_string(), CDomain::AnyNat));
                let fd = expr_domain(&fenv, f)?;
                if !domain_nat_only(&fd) {
                    return None;
                }
                Some(CDomain::Pair(
                    Box::new(CDomain::AnyNat),
                    Box::new(CDomain::AnyNat),
                ))
            }
            _ => None,
        },
        DerivedRule::SwapPair => match dom {
            CDomain::Pair(a, b) => {
                let _ = (domain_nat_only(a), domain_nat_only(b));
                Some(CDomain::Pair(b.clone(), a.clone()))
            }
            _ => None,
        },
        DerivedRule::Loop { .. } | DerivedRule::Unsupported => None,
    }
}

fn check_derived_rules(
    key_domain: &CDomain,
    rules_fwd: &[DerivedRule],
    mut dom: CDomain,
) -> Option<CDomain> {
    for r in rules_fwd {
        dom = check_derived_rule(key_domain, &[], &dom, r)?;
    }
    Some(dom)
}

fn app_rule_fwd(rule: &DerivedRule, x: CExpr) -> CExpr {
    match rule {
        DerivedRule::XorScalar { other } => CExpr::Xor(Box::new(x), Box::new(other.clone())),
        DerivedRule::XorList { other } => CExpr::ZipMap {
            var_a: "x".to_string(),
            var_b: "y".to_string(),
            list_a: Box::new(x),
            list_b: Box::new(other.clone()),
            body: Box::new(CExpr::Xor(Box::new(var("x")), Box::new(var("y")))),
        },
        DerivedRule::AddMod { q, other, .. } => CExpr::ModAdd(
            Box::new(other.clone()),
            Box::new(x),
            *q,
        ),
        DerivedRule::SubMod { q, other, lhs_data } => {
            if *lhs_data {
                CExpr::ModSub(Box::new(x), Box::new(other.clone()), *q)
            } else {
                CExpr::ModSub(Box::new(other.clone()), Box::new(x), *q)
            }
        }
        DerivedRule::MapList { inner } => CExpr::MapList {
            var: "x".to_string(),
            list: Box::new(x),
            body: Box::new(app_rule_fwd(inner, var("x"))),
        },
        DerivedRule::RotList { left, amount } => CExpr::RotList {
            left: *left,
            list: Box::new(x),
            amount: Box::new(amount.clone()),
        },
        DerivedRule::ReverseList => CExpr::ReverseList(Box::new(x)),
        DerivedRule::Permute { perm, .. } => CExpr::LetIn {
            name: "__s".to_string(),
            value: Box::new(x),
            body: Box::new(CExpr::MapRange {
                var: "__i".to_string(),
                bound: Box::new(CExpr::Len(Box::new(var("__s")))),
                body: Box::new(CExpr::Index(
                    Box::new(var("__s")),
                    Box::new(CExpr::Index(
                        Box::new(list_nats_expr(perm)),
                        Box::new(var("__i")),
                    )),
                )),
            }),
        },
        DerivedRule::Sbox { table, .. } => CExpr::Index(
            Box::new(list_nats_expr(table)),
            Box::new(x),
        ),
        DerivedRule::Feistel { f } => CExpr::Pair(
            Box::new(CExpr::Snd(Box::new(x.clone()))),
            Box::new(CExpr::Xor(
                Box::new(CExpr::Fst(Box::new(x.clone()))),
                Box::new(CExpr::LetIn {
                    name: "__x".to_string(),
                    value: Box::new(CExpr::Snd(Box::new(x))),
                    body: Box::new(f.clone()),
                }),
            )),
        ),
        DerivedRule::SwapPair => CExpr::Pair(
            Box::new(CExpr::Snd(Box::new(x.clone()))),
            Box::new(CExpr::Fst(Box::new(x))),
        ),
        DerivedRule::Loop { .. } | DerivedRule::Unsupported => CExpr::Err,
    }
}

fn app_rule_inv(rule: &DerivedRule, x: CExpr) -> CExpr {
    match rule {
        DerivedRule::XorScalar { .. } | DerivedRule::XorList { .. } => {
            app_rule_fwd(rule, x)
        }
        DerivedRule::AddMod { q, other, .. } => {
            CExpr::ModSub(Box::new(x), Box::new(other.clone()), *q)
        }
        DerivedRule::SubMod { q, other, lhs_data } => {
            if *lhs_data {
                CExpr::ModAdd(Box::new(x), Box::new(other.clone()), *q)
            } else {
                CExpr::ModSub(Box::new(other.clone()), Box::new(x), *q)
            }
        }
        DerivedRule::MapList { inner } => CExpr::MapList {
            var: "x".to_string(),
            list: Box::new(x),
            body: Box::new(app_rule_inv(inner, var("x"))),
        },
        DerivedRule::RotList { left, amount } => CExpr::RotList {
            left: !*left,
            list: Box::new(x),
            amount: Box::new(amount.clone()),
        },
        DerivedRule::ReverseList => CExpr::ReverseList(Box::new(x)),
        DerivedRule::Permute { inv, .. } => CExpr::LetIn {
            name: "__s".to_string(),
            value: Box::new(x),
            body: Box::new(CExpr::MapRange {
                var: "__i".to_string(),
                bound: Box::new(CExpr::Len(Box::new(var("__s")))),
                body: Box::new(CExpr::Index(
                    Box::new(var("__s")),
                    Box::new(CExpr::Index(
                        Box::new(list_nats_expr(inv)),
                        Box::new(var("__i")),
                    )),
                )),
            }),
        },
        DerivedRule::Sbox { inv_table, .. } => CExpr::Index(
            Box::new(list_nats_expr(inv_table)),
            Box::new(x),
        ),
        DerivedRule::Feistel { f } => CExpr::Pair(
            Box::new(CExpr::Xor(
                Box::new(CExpr::Snd(Box::new(x.clone()))),
                Box::new(CExpr::LetIn {
                    name: "__x".to_string(),
                    value: Box::new(CExpr::Fst(Box::new(x.clone()))),
                    body: Box::new(f.clone()),
                }),
            )),
            Box::new(CExpr::Fst(Box::new(x))),
        ),
        DerivedRule::SwapPair => app_rule_fwd(rule, x),
        DerivedRule::Loop { .. } | DerivedRule::Unsupported => CExpr::Err,
    }
}

pub fn normalize_c_expr(e: &CExpr) -> CExpr {
    fn n(e: &CExpr) -> CExpr {
        match e {
            CExpr::Var(_) | CExpr::NatLit(_) | CExpr::BoolLit(_) | CExpr::ListNil
            | CExpr::NatList(_) | CExpr::Err => e.clone(),
            CExpr::Pair(a, b) => CExpr::Pair(Box::new(n(a)), Box::new(n(b))),
            CExpr::Fst(a) => {
                let na = n(a);
                match na {
                    CExpr::Pair(x, _) => *x,
                    other => CExpr::Fst(Box::new(other)),
                }
            }
            CExpr::Snd(a) => {
                let na = n(a);
                match na {
                    CExpr::Pair(_, y) => *y,
                    other => CExpr::Snd(Box::new(other)),
                }
            }
            CExpr::ListCons(a, b) => CExpr::ListCons(Box::new(n(a)), Box::new(n(b))),
            CExpr::MapList { var, list, body } => CExpr::MapList {
                var: var.clone(),
                list: Box::new(n(list)),
                body: Box::new(n(body)),
            },
            CExpr::MapRange { var, bound, body } => CExpr::MapRange {
                var: var.clone(),
                bound: Box::new(n(bound)),
                body: Box::new(n(body)),
            },
            CExpr::ZipMap { var_a, var_b, list_a, list_b, body } => CExpr::ZipMap {
                var_a: var_a.clone(),
                var_b: var_b.clone(),
                list_a: Box::new(n(list_a)),
                list_b: Box::new(n(list_b)),
                body: Box::new(n(body)),
            },
            CExpr::Len(a) => CExpr::Len(Box::new(n(a))),
            CExpr::Index(a, b) => CExpr::Index(Box::new(n(a)), Box::new(n(b))),
            CExpr::Add(a, b) => CExpr::Add(Box::new(n(a)), Box::new(n(b))),
            CExpr::Sub(a, b) => CExpr::Sub(Box::new(n(a)), Box::new(n(b))),
            CExpr::Mul(a, b) => CExpr::Mul(Box::new(n(a)), Box::new(n(b))),
            CExpr::Mod(a, b) => CExpr::Mod(Box::new(n(a)), Box::new(n(b))),
            CExpr::Xor(a, b) => CExpr::Xor(Box::new(n(a)), Box::new(n(b))),
            CExpr::BitAnd(a, b) => CExpr::BitAnd(Box::new(n(a)), Box::new(n(b))),
            CExpr::BitOr(a, b) => CExpr::BitOr(Box::new(n(a)), Box::new(n(b))),
            CExpr::Shl(a, b) => CExpr::Shl(Box::new(n(a)), Box::new(n(b))),
            CExpr::Shr(a, b) => CExpr::Shr(Box::new(n(a)), Box::new(n(b))),
            CExpr::Eq(a, b) => CExpr::Eq(Box::new(n(a)), Box::new(n(b))),
            CExpr::Lt(a, b) => CExpr::Lt(Box::new(n(a)), Box::new(n(b))),
            CExpr::Le(a, b) => CExpr::Le(Box::new(n(a)), Box::new(n(b))),
            CExpr::BNot(a) => CExpr::BNot(Box::new(n(a))),
            CExpr::BAnd(a, b) => CExpr::BAnd(Box::new(n(a)), Box::new(n(b))),
            CExpr::BOr(a, b) => CExpr::BOr(Box::new(n(a)), Box::new(n(b))),
            CExpr::Ite(c, t, f) => CExpr::Ite(Box::new(n(c)), Box::new(n(t)), Box::new(n(f))),
            CExpr::LetIn { name, value, body } => CExpr::LetIn {
                name: name.clone(),
                value: Box::new(n(value)),
                body: Box::new(n(body)),
            },
            CExpr::ModAdd(a, b, q) => CExpr::ModAdd(Box::new(n(a)), Box::new(n(b)), *q),
            CExpr::ModSub(a, b, q) => CExpr::ModSub(Box::new(n(a)), Box::new(n(b)), *q),
            CExpr::RotList { left, list, amount } => CExpr::RotList {
                left: *left,
                list: Box::new(n(list)),
                amount: Box::new(n(amount)),
            },
            CExpr::ReverseList(a) => CExpr::ReverseList(Box::new(n(a))),
        }
    }
    n(e)
}

pub fn compose_derived_fwd(rules: &[DerivedRule], input: CExpr) -> CExpr {
    rules
        .iter()
        .rev()
        .fold(input, |acc, r| app_rule_fwd(r, acc))
}

pub fn compose_derived_inv(rules: &[DerivedRule], input: CExpr) -> CExpr {
    rules.iter().fold(input, |acc, r| app_rule_inv(r, acc))
}

pub fn check_derived_rules_for_scheme(
    key_domain: &CDomain,
    msg_domain: &CDomain,
    rules_inv_order: &[DerivedRule],
) -> bool {
    let mut fwd: Vec<DerivedRule> = rules_inv_order.to_vec();
    fwd.reverse();
    check_derived_rules(key_domain, &fwd, msg_domain.clone()).is_some()
}
