//! Central attribute registry and static validator (Spec 14 J.7-4, DCL-02, DCL-03, G11).
//!
//! Single source of truth for all ProofOven attributes (`@name(...)` and normalized
//! `[name(...)]`), their allowed declaration targets, typed argument schemas, and
//! activation status (Active / Reserved for Phase 11 / Deprecated).

mod rational;
mod registry;
mod unattached;
mod validate;
mod validate_args;

pub use rational::{eval_positive_rational, PositiveRational};
pub(crate) use rational::eval_exact_rational_strings;
pub use registry::{
    all_attrs, has_attr, has_ct_attr, has_secret_attr, is_valid_allow_tag, lookup_attr,
    AttrArgSchema, AttrSpec, AttrStatus, AttrTarget, ALLOWED_ALLOW_TAGS, ALLOWED_DEVICE_TARGETS,
    ALLOWED_LATEX_KEYS, ALLOWED_ROLE_KEYS, ATTR_REGISTRY,
};
pub use validate::check_attributes;
