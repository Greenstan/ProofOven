//! Capture-avoiding variable substitution and loop flattening for derived rules.

use super::types::{CExpr, DerivedRule};

pub(super) fn var(name: &str) -> CExpr {
    CExpr::Var(name.to_string())
}
pub(super) fn list_nats_expr(xs: &[u64]) -> CExpr {
    CExpr::NatList(xs.to_vec())
}
fn subst_expr_var(expr: &CExpr, name: &str, repl: &CExpr) -> CExpr {
    match expr {
        CExpr::Var(n) if n == name => repl.clone(),
        CExpr::Var(_) | CExpr::NatLit(_) | CExpr::BoolLit(_) | CExpr::ListNil
        | CExpr::NatList(_) | CExpr::Err => expr.clone(),
        CExpr::Pair(a, b) => CExpr::Pair(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::Fst(a) => CExpr::Fst(Box::new(subst_expr_var(a, name, repl))),
        CExpr::Snd(a) => CExpr::Snd(Box::new(subst_expr_var(a, name, repl))),
        CExpr::ListCons(a, b) => CExpr::ListCons(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::MapList { var: v, list, body } => {
            let list2 = subst_expr_var(list, name, repl);
            let body2 = if v == name {
                (**body).clone()
            } else {
                subst_expr_var(body, name, repl)
            };
            CExpr::MapList {
                var: v.clone(),
                list: Box::new(list2),
                body: Box::new(body2),
            }
        }
        CExpr::MapRange { var: v, bound, body } => {
            let bound2 = subst_expr_var(bound, name, repl);
            let body2 = if v == name {
                (**body).clone()
            } else {
                subst_expr_var(body, name, repl)
            };
            CExpr::MapRange {
                var: v.clone(),
                bound: Box::new(bound2),
                body: Box::new(body2),
            }
        }
        CExpr::ZipMap {
            var_a,
            var_b,
            list_a,
            list_b,
            body,
        } => {
            let la = subst_expr_var(list_a, name, repl);
            let lb = subst_expr_var(list_b, name, repl);
            let body2 = if var_a == name || var_b == name {
                (**body).clone()
            } else {
                subst_expr_var(body, name, repl)
            };
            CExpr::ZipMap {
                var_a: var_a.clone(),
                var_b: var_b.clone(),
                list_a: Box::new(la),
                list_b: Box::new(lb),
                body: Box::new(body2),
            }
        }
        CExpr::Len(a) => CExpr::Len(Box::new(subst_expr_var(a, name, repl))),
        CExpr::Index(a, b) => CExpr::Index(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::Add(a, b) => CExpr::Add(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::Sub(a, b) => CExpr::Sub(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::Mul(a, b) => CExpr::Mul(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::Mod(a, b) => CExpr::Mod(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::Xor(a, b) => CExpr::Xor(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::BitAnd(a, b) => CExpr::BitAnd(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::BitOr(a, b) => CExpr::BitOr(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::Shl(a, b) => CExpr::Shl(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::Shr(a, b) => CExpr::Shr(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::Eq(a, b) => CExpr::Eq(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::Lt(a, b) => CExpr::Lt(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::Le(a, b) => CExpr::Le(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::BNot(a) => CExpr::BNot(Box::new(subst_expr_var(a, name, repl))),
        CExpr::BAnd(a, b) => CExpr::BAnd(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::BOr(a, b) => CExpr::BOr(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
        ),
        CExpr::Ite(c, t, f) => CExpr::Ite(
            Box::new(subst_expr_var(c, name, repl)),
            Box::new(subst_expr_var(t, name, repl)),
            Box::new(subst_expr_var(f, name, repl)),
        ),
        CExpr::LetIn { name: v, value, body } => {
            let value2 = subst_expr_var(value, name, repl);
            let body2 = if v == name {
                (**body).clone()
            } else {
                subst_expr_var(body, name, repl)
            };
            CExpr::LetIn {
                name: v.clone(),
                value: Box::new(value2),
                body: Box::new(body2),
            }
        }
        CExpr::ModAdd(a, b, q) => CExpr::ModAdd(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
            *q,
        ),
        CExpr::ModSub(a, b, q) => CExpr::ModSub(
            Box::new(subst_expr_var(a, name, repl)),
            Box::new(subst_expr_var(b, name, repl)),
            *q,
        ),
        CExpr::RotList { left, list, amount } => CExpr::RotList {
            left: *left,
            list: Box::new(subst_expr_var(list, name, repl)),
            amount: Box::new(subst_expr_var(amount, name, repl)),
        },
        CExpr::ReverseList(a) => CExpr::ReverseList(Box::new(subst_expr_var(a, name, repl))),
    }
}

fn subst_rule_var(rule: &DerivedRule, name: &str, repl: &CExpr) -> DerivedRule {
    match rule {
        DerivedRule::XorScalar { other } => DerivedRule::XorScalar {
            other: subst_expr_var(other, name, repl),
        },
        DerivedRule::XorList { other } => DerivedRule::XorList {
            other: subst_expr_var(other, name, repl),
        },
        DerivedRule::AddMod { q, other, lhs_data } => DerivedRule::AddMod {
            q: *q,
            other: subst_expr_var(other, name, repl),
            lhs_data: *lhs_data,
        },
        DerivedRule::SubMod { q, other, lhs_data } => DerivedRule::SubMod {
            q: *q,
            other: subst_expr_var(other, name, repl),
            lhs_data: *lhs_data,
        },
        DerivedRule::MapList { inner } => DerivedRule::MapList {
            inner: Box::new(subst_rule_var(inner, name, repl)),
        },
        DerivedRule::RotList { left, amount } => DerivedRule::RotList {
            left: *left,
            amount: subst_expr_var(amount, name, repl),
        },
        DerivedRule::ReverseList => DerivedRule::ReverseList,
        DerivedRule::Permute { perm, inv } => DerivedRule::Permute {
            perm: perm.clone(),
            inv: inv.clone(),
        },
        DerivedRule::Sbox { table, inv_table } => DerivedRule::Sbox {
            table: table.clone(),
            inv_table: inv_table.clone(),
        },
        DerivedRule::Feistel { f } => DerivedRule::Feistel {
            f: subst_expr_var(f, name, repl),
        },
        DerivedRule::SwapPair => DerivedRule::SwapPair,
        DerivedRule::Loop { values, var, body } => DerivedRule::Loop {
            values: values.clone(),
            var: var.clone(),
            body: if var == name {
                body.clone()
            } else {
                body.iter()
                    .map(|r| subst_rule_var(r, name, repl))
                    .collect()
            },
        },
        DerivedRule::Unsupported => DerivedRule::Unsupported,
    }
}

fn flatten_rule(rule: &DerivedRule) -> Vec<DerivedRule> {
    match rule {
        DerivedRule::Loop { values, var, body } => {
            let mut out = Vec::new();
            for &v in values.iter().rev() {
                for br in body {
                    let inst = subst_rule_var(br, var, &CExpr::NatLit(v));
                    out.extend(flatten_rule(&inst));
                }
            }
            out
        }
        _ => vec![rule.clone()],
    }
}

pub fn flatten_derived_rules(rules: &[DerivedRule]) -> Vec<DerivedRule> {
    rules.iter().flat_map(flatten_rule).collect()
}
