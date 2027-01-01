mod closures;
mod crypto_predicates;
mod diagnostics;
mod effects_expr;
mod effects_stmt;
mod entry;
mod expr_calls;
mod expr_flow;
mod expr_predicates;
mod hiding_check;
mod index;
mod interproc;
mod lattice;
mod mask_analysis;
mod proto_flow;
mod resolve;
mod scheme_helpers;
mod secret_seed;
mod state;
mod stmt_flow;

pub use self::lattice::{InfoFlowFinding, InfoFlowReport, Label};
pub use self::scheme_helpers::is_secret_name;

use proofoven_ir::TypedIr;
use proofoven_syntax::SourceFile;
use self::entry::contains_non_fn_entry_decl;
use self::state::InfoFlowAnalyzer;


/// Fast `Owl`-style information-flow pre-pass (`< 1 ms` typical).
///
/// Tracks `Secret` inputs, structurally inferred key/exponent parameters,
/// private witnesses, freshly sampled coins, implicit control-flow (`pc`)
/// dependencies, early-termination (`abort`/`verify`/`assert`) flows, first-class
/// closures/function references, field-sensitive tuples/structs/maps, import
/// aliases, and interprocedural user `fn` / `scheme` method summaries through
/// protocol rounds and `zk_tx` blocks. Taint is removed only when values are
/// genuinely hidden by a verified canonical cryptographic primitive (with a
/// valid key argument), verified group exponentiation (full-domain scalar),
/// single-use one-time pad masking, or explicit unshadowed `declassify(...)`,
/// and `E_INFOFLOW_SECRET_LEAK` is flagged with exact source spans on leaks to
/// `send`, `output`, or `leak` sinks.
pub fn check_infoflow(source: &SourceFile, ir: &TypedIr) -> InfoFlowReport {
    let mut analyzer = InfoFlowAnalyzer::default();
    for scheme in &ir.schemes {
        if scheme.effective_kind.is_some() || scheme.is_aead {
            analyzer
                .schemes
                .insert(scheme.qualified_name.clone(), scheme.clone());
        }
    }

    analyzer.has_non_fn_entry_decl = contains_non_fn_entry_decl(&source.items);

    // Index all imports, constants, type aliases, structs, algebras, schemes,
    // and user-defined functions before analyzing any protocol or function body.
    analyzer.index_top_decls(&source.items, &[]);

    // Seed any ZkTx private witnesses recorded in TypedIr.
    for zk in &ir.zktx_items {
        for wit in &zk.private_witnesses {
            analyzer.secret_vars.insert(wit.clone());
        }
    }

    analyzer.visit_top_decls(&source.items);

    InfoFlowReport {
        ok: analyzer.findings.is_empty(),
        secret_vars: analyzer.secret_vars.into_iter().collect(),
        declassified_vars: analyzer.declassified_vars.into_iter().collect(),
        findings: analyzer.findings,
    }
}
