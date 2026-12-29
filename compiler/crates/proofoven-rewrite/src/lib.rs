#![forbid(unsafe_code)]

pub mod engine;
pub mod finite_verify;
pub mod lang;
pub mod relational;
pub mod rules;
pub mod types;

pub use engine::{
    check_domain_split, check_secret_escape, estimate_egraph_mem_bytes, expr_to_sexp,
    free_var_names, prove_equiv, prove_equiv_relational, replay_trace, replay_trace_with_facts,
    simplify_mba,
};
pub use finite_verify::{eval_dist, tvd, verify_equiv_finite, ExactDist, FiniteDomain, Val};
pub use lang::{
    alpha_equiv, alpha_normalize, infer_dist_domain, infer_subtree_domain, infer_subtree_sort,
    bitvec_width_at_least, bitvec_width_covers, is_untyped_free_symbol, parse_dist_token,
    parse_expr, parse_typed_literal, parse_var_type_tag, tag_var_name, CryptoAnalysis,
    CryptoData, CryptoLang, DomainType, Sort, DEFAULT_GAME_MESSAGE_BITS,
};
pub use relational::{is_effectful_node, RelationalFact, RelationalFactStore};
pub use rules::{all_rules, rule_manifest, rules_for_stratum};
pub use types::*;

/// Verify whether a rewrite hint name is a registered, Lean-sound rule.
pub fn is_registered_rule(id: &str) -> bool {
    rule_manifest().iter().any(|r| r.id == id)
}
