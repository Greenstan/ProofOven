#![forbid(unsafe_code)]

pub mod engine;
pub mod finite_verify;
pub mod lang;
pub mod rules;
pub mod types;

pub use engine::{
    check_domain_split, check_secret_escape, expr_to_sexp, free_var_names, prove_equiv,
    replay_trace,
};
pub use finite_verify::{eval_dist, tvd, verify_equiv_finite, ExactDist, FiniteDomain, Val};
pub use lang::{
    alpha_equiv, alpha_normalize, infer_subtree_sort, parse_expr, CryptoAnalysis, CryptoData,
    CryptoLang, Sort,
};
pub use rules::{all_rules, rule_manifest, rules_for_stratum};
pub use types::*;

/// Verify whether a rewrite hint name is a registered, Lean-sound rule.
pub fn is_registered_rule(id: &str) -> bool {
    rule_manifest().iter().any(|r| r.id == id)
}
