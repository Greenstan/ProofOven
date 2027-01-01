//! Exact arbitrary-precision rational & symbolic advantage bound algebra (`PRF-19`).

mod big_nat;
mod bound_expr;
mod compare;
mod eval;
mod exact_rat;
mod format;
mod hybrid;
mod normalize;
mod parse;
mod parse_ops;
mod sym_coeff;
mod tests;

pub use big_nat::BigNat;
pub use bound_expr::{BoundExpr, BoundPoly, StatTerm};
pub use compare::BoundMismatch;
pub use exact_rat::ExactRat;
pub use format::{canonical_assump_name, format_expr_compact};
pub use hybrid::{extract_hybrid_multiplier, try_extract_hybrid_multiplier};
pub use parse::{
    parse_bound_ast, parse_bound_ast_lower, parse_bound_ast_lower_with_consts,
    parse_bound_ast_with_consts, parse_bound_str,
};
pub use sym_coeff::{AdvKey, SymCoeff};
