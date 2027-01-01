use std::collections::BTreeMap;

use proofoven_syntax::Expr;

use super::eval::eval_const_exact;
use super::exact_rat::ExactRat;
use super::format::format_expr_compact;
use super::normalize::expr_as_sym_coeff;
use super::sym_coeff::SymCoeff;

/// Extract a symbolic multiplier coefficient from a range expression like `1..=delta`,
/// `0..delta`, `0..=N`, `-5..N`, `1..=4`, or `0..q_H`.
/// Returns `Err` for reversed, empty, or non-positive concrete or symbolic ranges
/// (`R3-PRV-13`, `RT3-7-1`).
pub fn try_extract_hybrid_multiplier(range_expr: &Expr) -> Result<SymCoeff, String> {
    let count = match range_expr {
        Expr::Range {
            start,
            end,
            inclusive,
        } => {
            if let (Some(s), Some(e)) = (eval_const_exact(&start.node), eval_const_exact(&end.node))
            {
                let mut c = e.sub(&s);
                if *inclusive {
                    c = c.add(&ExactRat::one());
                }
                if !c.is_pos() {
                    return Err(format!(
                        "empty or reversed hybrid range '{}': step count is {}",
                        format_expr_compact(range_expr),
                        c.format_exact()
                    ));
                }
                return Ok(SymCoeff::constant_exact(c));
            }
            let end_c = expr_as_sym_coeff(&end.node)
                .unwrap_or_else(|| SymCoeff::var(format_expr_compact(&end.node)));
            let start_c = expr_as_sym_coeff(&start.node)
                .unwrap_or_else(|| SymCoeff::var(format_expr_compact(&start.node)));
            let minus_one = ExactRat::from_i64(-1);
            let mut c = end_c;
            c.add_assign(&start_c.scale_exact(&minus_one));
            if *inclusive {
                c.add_assign(&SymCoeff::constant_exact(ExactRat::one()));
            }
            c
        }
        _ => expr_as_sym_coeff(range_expr)
            .unwrap_or_else(|| SymCoeff::var(format_expr_compact(range_expr))),
    };

    // RT3-7-1: Every valid hybrid step count MUST be provably non-negative and non-zero
    // (no negative symbolic or constant terms, not identically zero, and at least one
    // positive symbolic term or positive constant term).
    let has_pos_sym = count
        .exact_terms
        .iter()
        .any(|(mono, v)| !mono.is_empty() && v.is_pos());
    let const_part = count
        .exact_terms
        .get(&BTreeMap::new())
        .cloned()
        .unwrap_or_else(ExactRat::zero);
    if count.is_zero() || count.has_negative_term() || (!has_pos_sym && !const_part.is_pos()) {
        return Err(format!(
            "invalid or non-positive symbolic hybrid range '{}': step count '{}' is not provably positive",
            format_expr_compact(range_expr),
            count.format_inline()
        ));
    }

    Ok(count)
}

/// Extract a symbolic multiplier coefficient from a range expression (`R3-PRV-13`).
/// For reversed/empty concrete ranges returns `SymCoeff::zero()` (never silently clamps to `1`).
pub fn extract_hybrid_multiplier(range_expr: &Expr) -> SymCoeff {
    try_extract_hybrid_multiplier(range_expr).unwrap_or_default()
}
