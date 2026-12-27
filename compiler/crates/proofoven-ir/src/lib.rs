#![forbid(unsafe_code)]

pub mod adequacy;
pub mod bigo;
pub mod diag;
pub mod lower;
pub mod primitives;
pub mod typecheck;
pub mod types;

pub use adequacy::check_adequacy;
pub use bigo::analyze_bigo;
pub use diag::*;
pub use lower::{lower_protocol_irs, parse_corruption_mode};
pub use primitives::{
    lookup_primitive, lookup_weak_or_broken_primitive, scan_legacy_primitives,
    LegacyPrimitiveFinding, PrimitiveInfo, PrimitiveStatus,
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
