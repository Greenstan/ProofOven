use std::collections::{BTreeMap, BTreeSet};

use proofoven_ir::TypedIr;
use proofoven_syntax::{Expr, Param, Span, Spanned, Stmt, TopDecl};

use crate::bound_algebra::BoundExpr;
use crate::estimator::RefineProfile;
use crate::game_lower::{FileLowerContext, ResolvedGame};
use crate::types::ProverConfig;

use super::secret_ownership::SecretOwnershipContext;

pub(super) struct ReductionDecl<'a> {
    pub(super) params: &'a [Param],
    pub(super) assumption: Option<&'a Spanned<Expr>>,
    pub(super) body: &'a [Spanned<Stmt>],
    pub(super) methods: &'a [Spanned<TopDecl>],
}

pub(super) struct ProofContext<'a> {
    pub(super) ir: &'a TypedIr,
    pub(super) cfg: &'a ProverConfig,
    pub(super) lemma_bounds: BTreeMap<String, BoundExpr>,
    pub(super) lemma_claims: BTreeMap<String, (String, String)>,
    pub(super) lemma_assumptions: BTreeMap<String, Vec<String>>,
    pub(super) lemma_keys: BTreeSet<String>,
    pub(super) impure_fns: BTreeSet<String>,
    pub(super) file_lower_ctx: FileLowerContext,
    pub(super) known_decls: BTreeSet<String>,
    pub(super) declared_callables: BTreeSet<String>,
    pub(super) declared_assumptions: BTreeSet<String>,
    pub(super) imported_assumptions: BTreeSet<String>,
    pub(super) imported_notions: BTreeSet<String>,
    pub(super) qualified_games: BTreeMap<String, ResolvedGame>,
    pub(super) reductions: BTreeMap<String, ReductionDecl<'a>>,
    pub(super) assumption_games: BTreeMap<String, (Vec<Spanned<Stmt>>, Vec<Spanned<Stmt>>)>,
    pub(super) defined_protocols: BTreeSet<String>,
    pub(super) defined_functionalities: BTreeSet<String>,
    pub(super) defined_modules: BTreeSet<String>,
    pub(super) defined_schemes: BTreeSet<String>,
    pub(super) defined_functor_schemes: BTreeSet<String>,
    pub(super) declared_scheme_params: BTreeSet<String>,
    pub(super) defined_stubs: BTreeSet<String>,
    pub(super) defined_simulators: BTreeSet<String>,
    pub(super) protocol_threats: BTreeMap<String, String>,
    pub(super) protocol_realizes: BTreeMap<String, Option<String>>,
    pub(super) protocol_assumptions: BTreeMap<String, Vec<String>>,
    pub(super) functionality_parties: BTreeMap<String, Vec<String>>,
    pub(super) protocol_parties: BTreeMap<String, Vec<String>>,
    pub(super) simulators: BTreeMap<String, (Span, &'a [Spanned<Stmt>])>,
    pub(super) simulator_targets: BTreeMap<String, (String, String)>,
    pub(super) refine_map: BTreeMap<String, RefineProfile>,
    pub(super) all_decls: Vec<&'a Spanned<TopDecl>>,
    pub(super) decl_scopes: Vec<String>,
    pub(super) rewrite_rule_ids: BTreeSet<String>,
    pub(super) secrets: SecretOwnershipContext,
    pub(super) has_file_rom_or_fs: bool,
    pub(super) has_file_zkp: bool,
}
