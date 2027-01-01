#![forbid(unsafe_code)]

pub mod adequacy;
pub mod assumptions;
pub mod attrs;
pub mod audit_types;
pub mod bigo;
pub mod call_schema;
pub mod diag;
pub mod diag_registry;
pub mod flow;
pub mod freshness;
pub mod invert;
pub mod limits;
pub mod lower;
pub mod names;
pub mod protocol_check;
pub mod primitives;
pub mod provenance;
pub mod resolve;
pub mod scheme_roles;
pub mod schemes;
pub mod stdlib_api;
pub mod threat;
pub mod type_canon;
pub mod typecheck;
pub mod types;

pub use adequacy::check_adequacy;
pub use bigo::analyze_bigo;
pub use diag::*;
pub use lower::{
    collect_used_parties, lower_protocol_irs, parse_corruption_mode, parse_corruption_threshold,
};
pub use primitives::{
    all_primitives, lookup_primitive, lookup_weak_or_broken_primitive, scan_legacy_primitives,
    CapTag, LegacyPrimitiveFinding, PrimitiveInfo, PrimitiveKind, PrimitiveStatus, SignatureSpec,
    ViewTrait,
};
pub use provenance::{
    ClaimAuditRecord, ClaimProvenance, ToolchainAudit, ToolchainPinStatus, ToolchainRecord,
};
pub use resolve::{
    curated_combinators, expand_cap_closure, resolve_primitive, resolve_program_stubs,
    CombinatorRecipe, ProgramResolveReport, RankedCandidate, RejectedCandidate, ResolveOptions,
    ResolveOutcome, ResolveQuery, StubResolutionEntry, ThreatLevel, CAP_IMPLICATION_EDGES,
};
pub use types::*;

use proofoven_syntax::SourceFile;

#[derive(Debug, Clone)]
pub struct CompileResult {
    pub ir: TypedIr,
    pub diagnostics: Vec<DiagnosticEnvelope>,
}

/// Lower and statically analyze an `.oven` AST into canonical BLAKE3-hashed `TypedIr`.
pub fn lower_and_check(ast: SourceFile) -> CompileResult {
    let mut ir = lower::lower_ast(ast);
    let mut diagnostics = Vec::new();

    diagnostics.extend(typecheck::check_types(&ir));
    diagnostics.extend(adequacy::check_adequacy(&ir));
    let (estimates, bigo_diags) = bigo::analyze_bigo_with_diagnostics(&ir);
    ir.bigo_estimates = estimates;
    diagnostics.extend(bigo_diags);

    CompileResult { ir, diagnostics }
}
