//! First-class `scheme` kind inference, contract verification, parameter role inference,
//! and shared randomness detection (Spec 13 §4, §5 Step 2, §6.2; Spec 14 J.7-8; Spec 15 §3.3).
//!
//! Pure AST analyzer (`#![forbid(unsafe_code)]`, `wasm32`-clean): usable both via
//! `TypedIr.schemes` and standalone from `SourceFile` before lowering (G01).

mod analyze;
mod attrs;
mod body_warnings;
mod contract_helpers;
mod contracts_hash_commit;
mod contracts_kem;
mod contracts_mac_codec;
mod contracts_pke;
mod contracts_sig;
mod contracts_symenc;
mod kind_infer;
mod kinds;
mod probabilistic;
mod rational;
mod read_idents;
mod single;
mod types;

pub use analyze::analyze_all_schemes;
pub use kind_infer::check_theorem_claim_notions;
pub use kinds::{canonical_method_role, KindContract, MethodRoleSpec, SchemeKind};
pub use probabilistic::{is_expr_probabilistic, is_stmts_probabilistic};
pub use types::{InferredRoles, MethodParamInfo, SchemeDiag, SchemeInfo, SchemeMethodInfo};
