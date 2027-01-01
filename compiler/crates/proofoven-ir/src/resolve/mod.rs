//! Property-directed L0 -> L1 primitive resolution, capability implication closure,
//! theoretical impossibility detection, and exact MUS unsatisfiability diagnosis.

mod catalog;
mod constraints;
mod engine;
mod impossibility;
mod query;

pub use catalog::{
    certified_self_hosted_primitives, curated_combinators, expand_cap_closure,
    lookup_self_hosted_certified, CombinatorRecipe, SelfHostedCertifiedMeta,
    CAP_IMPLICATION_EDGES, CERTIFIED_SELF_HOSTED_PRIMITIVES, CURATED_COMBINATORS,
};
pub use engine::{resolve_primitive, resolve_program_stubs};
pub use query::{
    ProgramResolveReport, RankedCandidate, RejectedCandidate, ResolveOptions, ResolveOutcome,
    ResolveQuery, StubResolutionEntry, ThreatLevel,
};
