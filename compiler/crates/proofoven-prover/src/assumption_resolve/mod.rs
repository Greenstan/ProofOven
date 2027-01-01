//! Resolution of assumption arguments (`PRP(X)`, `PRF(F)`, `DDH(G)`, ...) to
//! catalogued stdlib primitives, declared algebras/curves, and in-scope user
//! declarations (`scheme`/`fn`/`stub`/parameters), with transitive call-graph
//! dependency analysis and scheme key-space derivation.

use std::collections::BTreeMap;

use crate::estimator::ResolvedAssumptionArg;

mod arg_resolve;
mod callgraph;
mod collect;
mod index;
mod metrics;
mod numeric_env;
mod resolve;

#[cfg(test)]
mod tests;

pub(crate) use numeric_env::{build_scoped_numeric_env, eval_numeric_str_with_env};
pub(crate) use resolve::resolve_assumptions;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum ResolutionIssueKind {
    UnresolvedArg,
    UserDefinedPrimitive,
}

#[derive(Debug, Clone)]
pub(crate) struct ResolutionIssue {
    pub assumption: String,
    pub arg: String,
    pub kind: ResolutionIssueKind,
    pub deps: Vec<String>,
}

#[derive(Debug, Clone, Default)]
pub(crate) struct ResolutionOutcome {
    pub resolved: BTreeMap<String, ResolvedAssumptionArg>,
    pub scheme_key_bits: Option<f64>,
    pub scheme_hash_out_bits: Option<f64>,
    pub scheme_mac_tag_bits: Option<f64>,
    pub issues: Vec<ResolutionIssue>,
}
