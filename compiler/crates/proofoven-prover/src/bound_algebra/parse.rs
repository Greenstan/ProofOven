use std::collections::{BTreeMap, BTreeSet};

use proofoven_syntax::{BinOp, Expr, UnaryOp};

use super::bound_expr::{BoundExpr, StatTerm};
use super::eval::apply_sqrt;
use super::exact_rat::ExactRat;
use super::format::{callee_name, format_expr_compact};
use super::parse_ops::{parse_bound_div, parse_bound_mul, parse_bound_pow};
use super::sym_coeff::SymCoeff;

/// Parse a `BoundExpr` directly from a `proofoven_syntax::Expr` using exact rational arithmetic
/// (upper-bound polarity: sound for LHS summed hop losses).
pub fn parse_bound_ast(expr: &Expr) -> BoundExpr {
    parse_bound_ast_with_consts(expr, &BTreeMap::new())
}

/// Parse a `BoundExpr` with lower-bound polarity (`RT-W1-5`): sound for RHS claimed bounds,
/// never inflating `sqrt(...)` via subadditive sum splitting or ceiling rational roots.
pub fn parse_bound_ast_lower(expr: &Expr) -> BoundExpr {
    parse_bound_ast_lower_with_consts(expr, &BTreeMap::new())
}

/// Parse a `BoundExpr` (upper-bound polarity) resolving lexical `const` definitions in `consts`
/// with cycle protection (`DS:EXT-GW5-108`).
pub fn parse_bound_ast_with_consts(expr: &Expr, consts: &BTreeMap<String, Expr>) -> BoundExpr {
    let mut visiting = BTreeSet::new();
    parse_bound_ast_polarity(expr, true, consts, &mut visiting)
}

/// Parse a `BoundExpr` (lower-bound polarity) resolving lexical `const` definitions in `consts`
/// with cycle protection (`DS:EXT-GW5-108`).
pub fn parse_bound_ast_lower_with_consts(
    expr: &Expr,
    consts: &BTreeMap<String, Expr>,
) -> BoundExpr {
    let mut visiting = BTreeSet::new();
    parse_bound_ast_polarity(expr, false, consts, &mut visiting)
}

pub(super) fn invalid_cyclic_const_bound(name: &str) -> BoundExpr {
    let mut out = BoundExpr::zero();
    out.insert_stat_term(
        StatTerm::Raw(format!("invalid_cyclic_const({name})")),
        ExactRat::one(),
    );
    out
}

pub(super) fn parse_bound_ast_polarity(
    expr: &Expr,
    upper: bool,
    consts: &BTreeMap<String, Expr>,
    visiting: &mut BTreeSet<String>,
) -> BoundExpr {
    // Handle lemma inequalities like `Pr[...] <= RHS` by extracting RHS.
    if let Expr::Binary { op: BinOp::Le, rhs, .. } = expr {
        return parse_bound_ast_polarity(&rhs.node, upper, consts, visiting);
    }

    match expr {
        Expr::Int(n) => BoundExpr::constant_exact(ExactRat::from_i128(*n)),
        Expr::BigInt(s) => {
            let cleaned: String = s.chars().filter(|&c| c != '_').collect();
            match ExactRat::from_decimal_str(&cleaned) {
                Some(v) => BoundExpr::constant_exact(v),
                None => {
                    let mut out = BoundExpr::zero();
                    out.insert_stat_term(
                        StatTerm::Raw(format!("invalid_bigint({s})")),
                        ExactRat::one(),
                    );
                    out
                }
            }
        }
        Expr::Float(x) => BoundExpr::constant_exact(ExactRat::from_f64(*x)),
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => parse_bound_ast_polarity(&inner.node, !upper, consts, visiting).negate(),
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => parse_bound_ast_polarity(&lhs.node, upper, consts, visiting)
            .add(&parse_bound_ast_polarity(&rhs.node, upper, consts, visiting)),
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => parse_bound_ast_polarity(&lhs.node, upper, consts, visiting)
            .add(&parse_bound_ast_polarity(&rhs.node, !upper, consts, visiting).negate()),
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => {
            parse_bound_mul(&lhs.node, &rhs.node, upper, consts, visiting)
        }
        Expr::Binary {
            op: BinOp::Div,
            lhs,
            rhs,
        } => {
            parse_bound_div(expr, &lhs.node, &rhs.node, upper, consts, visiting)
        }
        Expr::Binary {
            op: BinOp::Pow,
            lhs,
            rhs,
        } => {
            parse_bound_pow(expr, &lhs.node, &rhs.node, upper, consts, visiting)
        }
        Expr::Call { callee, args, .. } => {
            let cname = callee_name(&callee.node);
            if cname.eq_ignore_ascii_case("Adv") {
                let inner = args
                    .first()
                    .map(|a| format_expr_compact(&a.value.node))
                    .unwrap_or_else(|| "Unknown".to_string());
                return BoundExpr::adv(inner, SymCoeff::constant_exact(ExactRat::one()));
            }
            if cname.eq_ignore_ascii_case("sqrt") {
                if let Some(a0) = args.first() {
                    return apply_sqrt(
                        parse_bound_ast_polarity(&a0.value.node, upper, consts, visiting),
                        upper,
                    );
                }
            }
            if cname.eq_ignore_ascii_case("negl") {
                let p = args
                    .first()
                    .map(|a| format_expr_compact(&a.value.node))
                    .unwrap_or_else(|| "lambda".to_string());
                let mut out = BoundExpr::zero();
                out.insert_stat_term(StatTerm::Negl(p), ExactRat::one());
                return out;
            }
            if cname.eq_ignore_ascii_case("max") {
                let sub: Vec<BoundExpr> = args
                    .iter()
                    .map(|a| parse_bound_ast_polarity(&a.value.node, upper, consts, visiting))
                    .collect();
                return BoundExpr::max_all_with_polarity(&sub, upper);
            }
            let raw = format_expr_compact(expr);
            let mut out = BoundExpr::zero();
            out.insert_stat_term(StatTerm::Raw(raw), ExactRat::one());
            out
        }
        Expr::Ident(id) => {
            if id == "0" {
                return BoundExpr::zero();
            }
            if let Some(rhs) = consts.get(id) {
                if !visiting.insert(id.clone()) {
                    return invalid_cyclic_const_bound(id);
                }
                let resolved = parse_bound_ast_polarity(rhs, upper, consts, visiting);
                visiting.remove(id);
                return resolved;
            }
            let mut out = BoundExpr::zero();
            out.insert_stat_term(StatTerm::Raw(id.clone()), ExactRat::one());
            out
        }
        _ => {
            let raw = format_expr_compact(expr);
            let mut out = BoundExpr::zero();
            out.insert_stat_term(StatTerm::Raw(raw), ExactRat::one());
            out
        }
    }
}

/// Parse a `BoundExpr` from a textual formula such as
/// `"delta * Adv(DDH(G)) + 2 * Adv(DLOG(G)) + (q_H + delta)^2 / 2^lambda"`.
pub fn parse_bound_str(input: &str) -> BoundExpr {
    let trimmed = input.trim();
    if trimmed.is_empty() || trimmed == "0" {
        return BoundExpr::zero();
    }
    // Strip `Pr[...] <= ` prefix if present.
    let rhs = if let Some(idx) = trimmed.find("<=") {
        trimmed[idx + 2..].trim()
    } else {
        trimmed
    };
    if let Ok(spanned) = proofoven_syntax::parse_expr(rhs) {
        return parse_bound_ast(&spanned.node);
    }
    // Fallback: split on top-level '+' and parse atoms with exact rationals.
    let mut out = BoundExpr::zero();
    for term in split_top_level_plus(rhs) {
        let t = term.trim();
        if t.is_empty() || t == "0" {
            continue;
        }
        if let Some(v) = ExactRat::from_decimal_str(t) {
            out.add_assign(&BoundExpr::constant_exact(v));
        } else if let Some((n, d)) = t.split_once('/') {
            if let (Some(nv), Some(dv)) = (
                ExactRat::from_decimal_str(n.trim()),
                ExactRat::from_decimal_str(d.trim()),
            ) {
                if let Some(q) = nv.div(&dv) {
                    out.add_assign(&BoundExpr::constant_exact(q));
                    continue;
                }
            }
            out.insert_stat_term(StatTerm::Raw(t.to_string()), ExactRat::one());
        } else {
            out.insert_stat_term(StatTerm::Raw(t.to_string()), ExactRat::one());
        }
    }
    out
}

fn split_top_level_plus(s: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut start = 0usize;
    for (i, ch) in s.char_indices() {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            '+' if depth == 0 => {
                parts.push(&s[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    parts.push(&s[start..]);
    parts
}
