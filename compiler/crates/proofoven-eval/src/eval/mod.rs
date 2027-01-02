mod types;
mod session;
mod env;
mod inverse;
mod domain;
mod inverse_derive;
mod load;
mod load_register;
mod load_top_decl;
mod imports;
mod stmt;
mod pattern;
mod expr;
mod expr_ops;
mod call;
mod call_invoke;
mod exec_defs;
mod protocol;
mod scenario_gen;
mod scenario;
mod attack;
mod functionality;
mod functionality_helpers;
mod functor;
mod rewrite_types;
mod rewrite_stmts;
mod rewrite_defs;
mod redact;
mod value_helpers;
mod assign;
mod builtins_override;
mod free_vars;
mod ops_cmp;
mod ops_arith;
mod ops_div_inv;
mod ops_bits;
mod ops_shift_set;
mod type_check;

pub use session::{EvalSession, TrialSnapshot};
pub use types::{
    AttackMessage, BenchDef, ControlFlow, FnDef, FunctionalityDef, FunctionalityInstance,
    ImportedDefs, MAX_TREE_CALL_DEPTH, ProtocolDef, SBoxDef, ScenarioDef, SchemeInverseRedirect,
    TestDef, ZkTxDef,
};

pub(crate) use assign::{
    EvalLhsStep, LhsStep, assign_map_field, assign_nested_path_checked,
    assign_struct_field_checked, extract_nested_lhs_path,
};
pub(crate) use builtins_override::{
    checked_seq_index, try_call_builtin_override, value_len_extended,
};
pub(crate) use ops_arith::{eval_bin_add, eval_bin_mul, eval_bin_sub};
pub(crate) use ops_bits::{
    eval_bin_bitand, eval_bin_bitor, eval_bin_clmul, eval_bin_xor, eval_unary_bitnot,
    eval_unary_neg,
};
pub(crate) use ops_cmp::{
    compare_values, comparison_allows_literal, eval_bin_cmp, eval_bin_cmp_with_literal,
    eval_try_values_equal, eval_values_equal_with_literal,
};
pub(crate) use ops_div_inv::{eval_bin_div, eval_bin_mod, eval_bin_pow};
pub(crate) use ops_shift_set::{
    eval_bin_concat, eval_bin_in, eval_bin_inter, eval_bin_rotl, eval_bin_rotr, eval_bin_shl,
    eval_bin_shr, eval_bin_union,
};
pub(crate) use type_check::{coerce_and_check_type, type_needs_runtime_check_with_aliases};
pub(crate) use value_helpers::{
    coerce_for_type_expr, is_bits8_type_with_aliases, is_scalar_byte_type_with_aliases,
    type_needs_non_byte_coercion,
};
