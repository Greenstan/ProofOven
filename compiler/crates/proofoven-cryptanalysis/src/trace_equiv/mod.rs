#![forbid(unsafe_code)]

//! Pillar 6.2 — Clean-Room Unbounded Observational / Trace Equivalence Engine
//! (DeepSec / Tamarin diff-mode class) + CCSA Shared `.oven` Protocol IR Lowering.
//!
//! Pure-Rust, `wasm32`-compatible implementation reusing `symbolic_msr`'s equational
//! term algebra (`Term`, `Subst`, `apply_subst`, `unify_equational`):
//! - Equational theories: Diffie–Hellman commutativity & inverse cancellation,
//!   XOR AC-cancellation, symmetric/asymmetric encryption, digital signatures,
//!   cryptographic hashing, KDFs, and bilinear pairings (`pair_e`).
//! - Active Dolev–Yao frame static-equivalence checker (destructor asymmetry,
//!   equality tests, XOR cancellation, DH/pairing relations, constructor synthesis).
//! - Stateful trace-equivalence search with provably sound Partial-Order Reduction
//!   (DeepSec negative/positive phase compression, configurable via `use_por: bool`)
//!   and deterministic parallel frontier exploration (`rayon` on native, sequential
//!   on `wasm32`).
//! - Explicit deterministic safety budgets (`max_nodes`, `max_depth`, `max_mem_mb`,
//!   `timeout_ms`, `max_term_size`) — never OOMs or panics.
//! - Independent concrete re-execution of every distinguishing witness.
//! - CCSA Shared Protocol IR Lowering from `.oven` `TopDecl::Protocol` (single protocol
//!   with `diff(L, R)` annotations OR paired Left/Right protocols).

mod biframe_closure;
mod biterm;
mod expand;
mod lower_api;
mod lower_const;
mod lower_expr;
mod lower_proto;
mod lower_stmts;
mod lower_zip;
mod model;
mod recipe;
mod reexec;
mod static_equiv;
mod verify;

pub use biterm::BiTerm;
pub use lower_api::{
    lower_oven_pair_to_biprocess, lower_oven_to_biprocess, verify_oven_pair_trace_equiv,
    verify_oven_trace_equiv, CcsaProtocolModel,
};
pub use model::{
    BiAction, BiProcess, BiThread, DistinguishKind, DistinguishingTrace, EquivBudget,
    EquivVerdict, TraceStep,
};
pub use recipe::{Recipe, RecipeEvalError, RecipeTest, StaticDiffWitness};
pub use reexec::reexecute_distinguishing_trace;
pub use static_equiv::{check_static_equivalence, StaticEquivResult};
pub use verify::verify_trace_equivalence;
