use proofoven_syntax::*;

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::collect_all_top_decls;
use crate::types::TypedIr;

use super::abadi_needham_classify::check_abadi_needham_and_cbcmac;
use super::constant_time_summary::check_constant_time_decls;
use super::control_flow::check_control_flow_in_decls;
use super::cross_party_state::check_cross_party_and_wire_arity;
use super::decls_check::{check_duplicate_declarations, check_single_level_directive};
use super::decreases_check::check_decreases_measures;
use super::imports_and_scope::check_imports_and_names;
use super::impure_io::{check_impure_io_expr, check_impure_io_proof, check_impure_io_proto, check_impure_io_stmt, check_impure_io_stmts, collect_proof_referenced_fns};
use super::inverse_sig::check_static_types;
use super::legacy_and_xor::{check_ambiguous_xor_decls, check_legacy_primitive_guardrails};
use super::linear_env::check_linear_quantum_decls;
use super::match_and_verify::check_match_exhaustiveness_and_dropped_verify;
use super::refine_and_proof::{check_proof_aliases_and_simulators, check_refine_targets_and_thresholds};
use super::rigor_gpu_cohort::{check_admits_in_proof, check_cohort_declarations, is_gpu_hint, proto_has_stateful_loop_or_send, stmts_have_stateful_loop_or_send};
use super::schemes_calls_collect::check_schemes_impls_and_calls;
use super::schemes_calls_expr::emit_scheme_contract_diagnostics;
use super::well_formed::check_decl_well_formedness;
use super::zkp_verify::check_missing_zkp_verify;

/// Run static type, purity, constant-time, rigor-level, GPU-offload, and ZKP-verify checks.
pub fn check_types(ir: &TypedIr) -> Vec<DiagnosticEnvelope> {
    let mut diags = Vec::new();
    let all_decls = collect_all_top_decls(&ir.ast.items);

    // 0. Central attribute registry and static validation (J.7-4, DCL-02, DCL-03, G11)
    crate::attrs::check_attributes(ir, &all_decls, &mut diags);

    // 1. E_SYN_AMBIGUOUS_XOR (scoped alias-aware per DEEP-SYN-15)
    let empty_aliases = crate::type_canon::TypeAliasTable::new();
    check_ambiguous_xor_decls(&ir.ast.items, &empty_aliases, &mut diags);

    // 2. E_PROOF_IMPURE_IO
    let proof_fns = collect_proof_referenced_fns(&all_decls);
    for decl in &all_decls {
        match &decl.node {
            TopDecl::Protocol { body, .. } | TopDecl::Functionality { body, .. } => {
                check_impure_io_proto(body, &mut diags);
            }
            TopDecl::Game { patches, body, .. } => {
                for p in patches {
                    match &p.node {
                        GamePatch::Replace { target, replacement } => {
                            check_impure_io_expr(&target.node, target.span, &mut diags);
                            check_impure_io_expr(&replacement.node, replacement.span, &mut diags);
                        }
                        GamePatch::OnHandler { guard, body, .. } => {
                            if let Some(g) = guard {
                                check_impure_io_expr(&g.node, g.span, &mut diags);
                            }
                            check_impure_io_stmts(body, &mut diags);
                        }
                        GamePatch::Stmt(s) => check_impure_io_stmt(s, p.span, &mut diags),
                    }
                }
                check_impure_io_stmts(body, &mut diags);
            }
            TopDecl::Fn { name, body, .. } if proof_fns.contains(name) => {
                check_impure_io_stmts(body, &mut diags);
            }
            TopDecl::Theorem { proof, refine, headers, .. } => {
                if let Some(c) = &headers.claim {
                    check_impure_io_expr(&c.node, c.span, &mut diags);
                }
                if let Some(b) = &headers.bound {
                    check_impure_io_expr(&b.node, b.span, &mut diags);
                }
                check_impure_io_proof(proof, &mut diags);
                check_impure_io_stmts(refine, &mut diags);
            }
            TopDecl::Lemma { proof, .. } => {
                check_impure_io_proof(proof, &mut diags);
            }
            TopDecl::Reduction { body, methods, .. } => {
                check_impure_io_stmts(body, &mut diags);
                for m in methods {
                    if let TopDecl::Fn { body: mbody, .. } = &m.node {
                        check_impure_io_stmts(mbody, &mut diags);
                    }
                }
            }
            _ => {}
        }
    }

    // 3. Constant-time static analysis:
    //    E_TYPE_SECRET_BRANCH, E_TYPE_SECRET_INDEX, E_TYPE_SECRET_VARTIME_OP
    check_constant_time_decls(&all_decls, &mut diags);

    // 4. Rigor-level checks: E_L3_ADMIT_FORBIDDEN, W_DRAFT_SKETCH, W_ADMIT_HOP
    for decl in &all_decls {
        match &decl.node {
            TopDecl::Sketch { name, .. } => {
                if ir.level == Level::L3 {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_L3_ADMIT_FORBIDDEN",
                            OvenVerdict::Underbaked,
                            decl.span,
                            format!("sketch declaration '{name}' is forbidden at level L3"),
                        )
                        .with_cause(BurnCause::CapabilityGap)
                        .with_repair(format!("Replace 'sketch {name}' with a concrete definition before baking at L3.")),
                    );
                } else {
                    diags.push(
                        DiagnosticEnvelope::warning(
                            "W_DRAFT_SKETCH",
                            decl.span,
                            format!("draft sketch '{name}' present (level {:?}); LaTeX output tagged \\PODraft", ir.level),
                        ),
                    );
                }
            }
            TopDecl::Theorem { name, proof, .. } | TopDecl::Lemma { name, proof, .. } => {
                check_admits_in_proof(name, ir.level, proof, &mut diags);
            }
            _ => {}
        }
    }

    // 5. W_GPU_FALLBACK_CPU
    for decl in &all_decls {
        match &decl.node {
            TopDecl::Fn { attrs, name, body, .. } => {
                if is_gpu_hint(attrs) && stmts_have_stateful_loop_or_send(body) {
                    diags.push(
                        DiagnosticEnvelope::warning(
                            "W_GPU_FALLBACK_CPU",
                            decl.span,
                            format!(
                                "@device(gpu) on fn '{name}' contains stateful while/loop or message passing; falling back to CPU"
                            ),
                        )
                        .with_repair("Remove stateful loops/communication or drop @device(gpu) for this function."),
                    );
                }
            }
            TopDecl::Protocol { attrs, name, body, .. } => {
                if is_gpu_hint(attrs) && proto_has_stateful_loop_or_send(body) {
                    diags.push(
                        DiagnosticEnvelope::warning(
                            "W_GPU_FALLBACK_CPU",
                            decl.span,
                            format!(
                                "@device(gpu) on protocol '{name}' contains stateful while/loop or interactive message arrows; falling back to CPU"
                            ),
                        )
                        .with_repair("Apply @device(gpu) only to pure batch subroutines inside the protocol."),
                    );
                }
            }
            _ => {}
        }
    }

    // 6. W_MISSING_ZKP_VFY
    let local_fake_verify_fns = super::zkp_collect::collect_non_verifying_local_fns(&ir.ast.items);
    for decl in &all_decls {
        if let TopDecl::Protocol {
            name, params, body, ..
        } = &decl.node
        {
            let mut proto_fake_fns = local_fake_verify_fns.clone();
            for p in params {
                if matches!(
                    p.ty.as_ref(),
                    Some(TypeExpr::Named { path, .. }) if path.len() == 1 && path[0] == "Any"
                ) {
                    for m in ["verify", "zkp_vfy", "zkpVfy", "verify_partial_dec"] {
                        proto_fake_fns.insert(format!("{}.{m}", p.name));
                    }
                }
            }
            check_missing_zkp_verify(
                name,
                params,
                body,
                decl.span,
                &proto_fake_fns,
                &mut diags,
            );
        }
    }

    // 7. W_BROKEN_PRIMITIVE / W_LEGACY_PRIMITIVE
    check_legacy_primitive_guardrails(ir, &mut diags);

    // 8. E_COHORT_THRESHOLD_EXCEEDS_SIZE / W_COHORT_ZERO_THRESHOLD
    check_cohort_declarations(&all_decls, &mut diags);

    // 9. Abadi-Needham Principles 1-6 static protocol lints & W_CBCMAC_VARLEN
    check_abadi_needham_and_cbcmac(ir, &mut diags);

    // 10. Linear Qubit / QReg / Note no-cloning static check: E_TYPE_LINEAR_USE_AFTER_MOVE
    check_linear_quantum_decls(&all_decls, &mut diags);

    // 11. Exhaustive enum match check (E_TYPE_NON_EXHAUSTIVE_MATCH) and
    //     non-dropped verify* expression check (W_DROPPED_VERIFY / E_DROPPED_VERIFY)
    check_match_exhaustiveness_and_dropped_verify(ir, &all_decls, &mut diags);

    // 12. Refine target symbol and threshold sanity validation
    //     (E_REFINE_UNKNOWN_TARGET, E_REFINE_INVALID_THRESHOLD)
    check_refine_targets_and_thresholds(&ir.ast.items, &all_decls, &mut diags);

    // 12b. Proof-DSL validation: deprecated tactic aliases (W_DEPRECATED_ATTR)
    //      and `case ... using Sim` simulator resolution (E_NAME_UNDEFINED).
    check_proof_aliases_and_simulators(&all_decls, &mut diags);

    // 13. Cross-party private variable scoping (E_TYPE_CROSS_PARTY_READ)
    //     and explicit recv wire tuple arity checking (E_TYPE_WIRE_ARITY_MISMATCH)
    check_cross_party_and_wire_arity(&all_decls, &mut diags);

    // 14. Sink-based affine freshness for `<-$` nonces (E_TYPE_NONCE_REUSE)
    crate::freshness::check_nonce_freshness_decls(ir, &mut diags);

    // 15. Termination `decreases` measure validation (DCL-22, E_LEAN_TERMINATION_UNPROVED)
    check_decreases_measures(ir, &all_decls, &mut diags);

    // 16. Single top-level `level` directive (DCL-17, E_LEVEL_DUPLICATE)
    check_single_level_directive(&ir.ast.items, &mut diags);

    // 17. Duplicate top-level, struct-field, and enum-variant declarations (DCL-04, E_DUPLICATE_DECL)
    check_duplicate_declarations(&ir.ast.items, &mut diags);

    // 18. Static import validation (E_IMPORT_NOT_FOUND) and L1-L3 name resolution (E_NAME_UNDEFINED)
    check_imports_and_names(ir, &mut diags);

    // 19. Bidirectional static typechecking & call arity (J.7-3, CHK-01, DCL-25, DCL-28, G12)
    check_static_types(ir, &all_decls, &mut diags);

    // 20. Wave 3 Scheme & Module static checks, D1 `impl` warning, and non-callable call checks
    //     (W_IMPL_IGNORED, E_SCHEME_UNKNOWN_KIND, W_SCHEME_SHADOWS_STDLIB,
    //      E_SCHEME_INSTANTIATION_UNSUPPORTED, E_MODULE_INSTANTIATION_UNSUPPORTED,
    //      E_CALL_NON_CALLABLE)
    check_schemes_impls_and_calls(ir, &mut diags);

    // 21. Wave 4 Scheme kind inference, contract verification, role inference, and body warnings
    //     (Spec 13 §4, §5 Step 2, §6.2; Spec 14 J.7-8; Spec 15 §3.3)
    emit_scheme_contract_diagnostics(ir, &mut diags);

    // 22. Protocol/functionality header clause validation (PRO-03, PRO-20, PRO-26)
    //     and closed stub constraint tags (DCL-18).
    crate::protocol_check::check_protocol_header_clauses(&all_decls, &mut diags);
    crate::protocol_check::check_stub_constraints(&all_decls, &mut diags);
    crate::protocol_check::check_scenario_clauses(&all_decls, &mut diags);

    // 23. Control-flow context validation (`break`/`continue` outside loops, top-level `return`)
    //     and declaration well-formedness (`secparam`, `type` alias, `algebra` alias, `sbox` table len).
    check_control_flow_in_decls(&ir.ast.items, false, 0, &mut diags);
    check_decl_well_formedness(ir.level, &ir.ast.items, &all_decls, &mut diags);

    diags
}

