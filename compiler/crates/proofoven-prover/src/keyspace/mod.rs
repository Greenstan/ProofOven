//! Key-space derivation from scheme `keygen`/key parameter types and from
//! theorem-game key samples / keyed primitive calls.

use std::collections::BTreeMap;

use proofoven_syntax::{Param, Spanned, Stmt, TypeExpr};

mod binary_arith;
mod binary_bitwise;
mod bit_intervals;
mod const_bits;
mod const_bits_arith;
mod control_flow;
mod entropy_val;
mod expr_entropy;
mod key_scan;
mod pattern_bind;
mod type_dist;

pub type NumericEnv = BTreeMap<String, f64>;
pub type TypeAliasEnv = BTreeMap<String, TypeExpr>;
pub type FnDefs = BTreeMap<String, (Vec<Param>, Vec<Spanned<Stmt>>)>;

pub(super) const MAX_CONST_BITS: usize = 4096;
pub(super) const MAX_BIT_INTERVALS: usize = 64;
pub(super) const MAX_HELPER_DEPTH: usize = 16;

pub use key_scan::game_keyspace_bits;
pub use type_dist::dist_bits;

pub(crate) use key_scan::{
    game_keyspace_bits_with_aliases, keygen_return_entropy_bits_with_aliases,
    method_return_width_bits_with_aliases, scheme_method_keyspace_bits_with_aliases,
};
pub(crate) use type_dist::{
    dist_bits_for_estimator, eval_expr_numeric, eval_secret_key_type_bits_with_aliases,
    eval_type_bits_with_aliases, is_key_param_name, type_arg_numeric,
};
