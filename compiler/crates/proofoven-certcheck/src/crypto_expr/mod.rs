//! Independent pure-Rust mirror of `lean/ProofOven/Kernel/CryptoExpr.lean`:
//! deep-embedded `CryptoExpr` AST, resource-limit validator, capture-avoiding
//! substitution `subst_expr`, verified pattern matcher `match_pat`, exact 152-rule
//! canonical table, subexpression path navigation `apply_rule_at`, and trace replayer.

mod guards;
mod replay;
mod rules;
mod subst;
mod types;

pub use replay::{apply_rule_at, apply_rule_root, replay_crypto_expr_steps};
pub use rules::{canonical_rule_ids, canonical_rule_table, lookup_rule, lookup_rule_ref};
pub use subst::{
    extract_canonical_key_pair_id, has_free_var, has_sample, is_closed_expr, is_pure_public_const,
    match_pat, rename_free_var, subst_expr, validate_expr_limits,
};
pub use types::{
    CryptoBinOp, CryptoConst, CryptoExpr, CryptoExprStep, CryptoUnOp, ExprLimitError, ExprPath,
    ReplayError, RewriteDir, RewriteRule,
};
