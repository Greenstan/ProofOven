mod ast_helpers;
mod ctx;
mod ctx_scan;
mod idents;
mod protocol;
mod protocol_info;
mod strip;
mod threat_parse;

use proofoven_syntax::{SourceFile, Spanned, TopDecl};
use serde_json::Value;

use crate::types::{Effect, TypedIr};

use ctx::LowerCtx;
use protocol::collect_functionality_parties;
use strip::strip_top_decls;

pub use protocol::{collect_used_parties, lower_cohort_decls, lower_protocol_irs};
pub use protocol_info::stmts_refresh_state;
pub use threat_parse::{eval_const_u64, parse_corruption_mode, parse_corruption_threshold};

pub(crate) use ast_helpers::{
    callee_base_name, callee_base_name_of_call, expr_contains_verify_call,
    expr_contains_verify_call_excluding_local_fns, expr_dotted_path, extract_device_hint,
    format_expr, is_io_expr, is_local_fake_dotted,
};
pub(crate) use idents::{
    collect_all_top_decls, collect_expr_idents, collect_pattern_idents, collect_stmt_idents,
    collect_stmts_idents,
};

/// Lower a `SourceFile` AST into a stratified, dual-BLAKE3-digested `TypedIr`.
pub fn lower_ast(ast: SourceFile) -> TypedIr {
    let blake3_digest = canonical_ast_digest(&ast.items);

    let mut stripped_items = ast.items.clone();
    let stripped_non_semantic_count = strip_top_decls(&mut stripped_items);
    let proof_pure_digest = canonical_ast_digest(&stripped_items);

    let mut ctx = LowerCtx::default();
    ctx.functionality_parties = collect_functionality_parties(&ast.items);
    ctx.visit_top_decls(&ast.items);

    let effects = if ctx.effects.is_empty() {
        vec![Effect::Pure]
    } else {
        ctx.effects.into_iter().collect()
    };

    let schemes = crate::schemes::analyze_all_schemes(&ast);

    TypedIr {
        blake3_digest,
        proof_pure_digest,
        level: ctx.level,
        bitword_items: ctx.bitword_items,
        alglatq_items: ctx.alglatq_items,
        proto_items: ctx.proto_items,
        zktx_items: ctx.zktx_items,
        theorem_items: ctx.theorem_items,
        effects,
        bigo_estimates: Vec::new(),
        stripped_non_semantic_count,
        schemes,
        ast,
    }
}

/// Serialize AST items canonically with `span` fields stripped so formatting or
/// line-number shifts from removed non-semantic nodes cannot perturb digests.
fn canonical_ast_digest(items: &[Spanned<TopDecl>]) -> String {
    let mut val = serde_json::to_value(items).unwrap_or(Value::Null);
    remove_spans(&mut val);
    let bytes = serde_json::to_vec(&val).unwrap_or_default();
    blake3::hash(&bytes).to_hex().to_string()
}

fn remove_spans(val: &mut Value) {
    match val {
        Value::Object(map) => {
            map.remove("span");
            for v in map.values_mut() {
                remove_spans(v);
            }
        }
        Value::Array(arr) => {
            for v in arr.iter_mut() {
                remove_spans(v);
            }
        }
        _ => {}
    }
}
