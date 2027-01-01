//! Protocol, ZKP, Fiat-Shamir, nonce-reuse, and evaluator-backed cipher falsification.

mod ast_helpers;
mod bruteforce_helpers;
mod bruteforce_probe;
mod caesar;
mod driver;
mod ecb;
mod eval_dispatch;
mod eval_session;
mod feistel_bind;
mod feistel_probe;
mod frozen_heart;
mod key_reuse_free_vars;
mod key_reuse_game;
mod key_reuse_match;
mod keyspace;
mod linear_big;
mod linear_scalar;
mod linear_vector;
mod nonce_algebra;
mod nonce_proto;
mod nonce_slots;
mod replay;
mod scheme_games;
mod scheme_games_sign_aead;
mod substitution;
mod value_conv;
mod vigenere_eq;
mod vigenere_two_arg;
mod zkp_vfy;

#[cfg(test)]
mod tests;

pub use driver::{falsify_protocols, falsify_protocols_with_options, ProtoFalsifyResult};

pub(crate) use ast_helpers::format_expr_compact;
