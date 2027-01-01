//! Structured threat model grammar and validator (Spec 14 PRO-01, PRF-09; Spec 15 F5, F6).
//!
//! Parses and validates `threat` clauses on `protocol`, `theorem`, and `lemma` declarations
//! against a closed cryptographic vocabulary covering corruption modes, adaptivity,
//! adversary classes, corruption thresholds, idealized oracle/group models, and explicit
//! quoted `label "..."` annotations. Unrecognized, misspelled, malformed, or contradictory
//! clauses are rejected with actionable did-you-mean suggestions (`E_THREAT_INVALID`).

mod bounds;
mod clauses;
mod lexer;
mod model;
mod modes;
mod parser;
mod suggest;

pub use model::{
    AdversaryClass, IdealizedModel, ParsedThreat, ThreatAdaptivity, ThreatMode, ThreatParseError,
    ThreatThreshold,
};
pub use parser::parse_structured_threat;
pub use suggest::did_you_mean;
