use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::attrs::{has_ct_attr, has_secret_attr};
use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::{
    callee_base_name, callee_base_name_of_call, collect_all_top_decls, collect_expr_idents,
    collect_pattern_idents, collect_stmt_idents, collect_stmts_idents, expr_contains_verify_call,
    lower_cohort_decls, extract_device_hint, format_expr, is_bit_level_type, is_io_expr,
};
use crate::primitives::{lookup_primitive_or_alias, scan_legacy_primitives, PrimitiveKind, PrimitiveStatus};
use crate::schemes::{canonical_method_role, SchemeKind};
use crate::type_canon::{
    canonicalize_type, comparison_rule, eval_const_u128, types_compatible, CanonType, FnSig,
    ModSpec, TypeAliasTable,
};
use crate::types::TypedIr;

/// Run static type, purity, constant-time, rigor-level, GPU-offload, and ZKP-verify checks.
pub fn check_types(ir: &TypedIr) -> Vec<DiagnosticEnvelope> {
    let mut diags = Vec::new();
    let all_decls = collect_all_top_decls(&ir.ast.items);

    // 0. Central attribute registry and static validation (J.7-4, DCL-02, DCL-03, G11)
    crate::attrs::check_attributes(ir, &all_decls, &mut diags);

    // 1. E_SYN_AMBIGUOUS_XOR
    for decl in &all_decls {
        check_ambiguous_xor_decl(&decl.node, &mut diags);
    }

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
    for decl in &all_decls {
        if let TopDecl::Protocol { name, body, .. } = &decl.node {
            check_missing_zkp_verify(name, body, decl.span, &mut diags);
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

fn check_legacy_primitive_guardrails(ir: &TypedIr, diags: &mut Vec<DiagnosticEnvelope>) {
    let mut emitted: BTreeSet<(&'static str, String)> = BTreeSet::new();
    for finding in scan_legacy_primitives(&ir.ast) {
        if finding.allowed_by_attr {
            continue;
        }
        let key = (finding.primitive.name, finding.context.clone());
        if !emitted.insert(key) {
            continue;
        }
        match finding.primitive.status {
            PrimitiveStatus::Broken => {
                diags.push(
                    DiagnosticEnvelope::warning(
                        "W_BROKEN_PRIMITIVE",
                        finding.span,
                        format!(
                            "broken/toy primitive `{}` used in {} ({}); replace with {}",
                            finding.primitive.name,
                            finding.context,
                            finding.primitive.broken_assumption,
                            finding.primitive.replacement
                        ),
                    )
                    .with_repair(format!(
                        "Replace `{}` with {}.",
                        finding.primitive.name, finding.primitive.replacement
                    ))
                    .with_repair(
                        "For educational/historical scripts, silence this warning with `@allow(legacy_primitive)`.",
                    ),
                );
            }
            PrimitiveStatus::Legacy => {
                diags.push(
                    DiagnosticEnvelope::warning(
                        "W_LEGACY_PRIMITIVE",
                        finding.span,
                        format!(
                            "deprecated/weak legacy primitive `{}` used in {} ({}); replace with {}",
                            finding.primitive.name,
                            finding.context,
                            finding.primitive.broken_assumption,
                            finding.primitive.replacement
                        ),
                    )
                    .with_repair(format!(
                        "Replace `{}` with {}.",
                        finding.primitive.name, finding.primitive.replacement
                    ))
                    .with_repair(
                        "For legacy interop or educational scripts, silence this warning with `@allow(legacy_primitive)`.",
                    ),
                );
            }
            PrimitiveStatus::Recommended => {}
        }
    }
}

// ---------------------------------------------------------------------------
// 1. E_SYN_AMBIGUOUS_XOR
// ---------------------------------------------------------------------------

fn check_ambiguous_xor_decl(decl: &TopDecl, diags: &mut Vec<DiagnosticEnvelope>) {
    let mut env = BTreeSet::new();
    match decl {
        TopDecl::Fn { params, body, .. } => {
            for p in params {
                if p.ty.as_ref().is_some_and(is_bit_level_type) {
                    env.insert(p.name.clone());
                }
            }
            check_xor_stmts(body, &mut env, diags);
        }
        TopDecl::SBox { param, body, table, .. } => {
            if param.ty.as_ref().is_some_and(is_bit_level_type) {
                env.insert(param.name.clone());
            }
            if let Some(tbl) = table {
                for e in tbl {
                    check_xor_expr(&e.node, e.span, &env, diags);
                }
            }
            check_xor_stmts(body, &mut env, diags);
        }
        TopDecl::Protocol { body, .. } | TopDecl::Functionality { body, .. } => {
            check_xor_proto(body, &mut env, diags);
        }
        TopDecl::ZkTx { public_params, private_params, requires, .. } => {
            for p in public_params.iter().chain(private_params.iter()) {
                if p.ty.as_ref().is_some_and(is_bit_level_type) {
                    env.insert(p.name.clone());
                }
            }
            check_xor_stmts(requires, &mut env, diags);
        }
        TopDecl::Const { ty, value, .. } => {
            if ty.as_ref().is_some_and(is_bit_level_type) {
                // Check value directly even without name binding.
                check_xor_expr(&value.node, value.span, &env, diags);
            } else {
                check_xor_expr(&value.node, value.span, &env, diags);
            }
        }
        TopDecl::Reduction { params, body, methods, .. } => {
            for p in params {
                if p.ty.as_ref().is_some_and(is_bit_level_type) {
                    env.insert(p.name.clone());
                }
            }
            check_xor_stmts(body, &mut env, diags);
            for m in methods {
                check_ambiguous_xor_decl(&m.node, diags);
            }
        }
        TopDecl::Game { body, .. }
        | TopDecl::Simulator { body, .. }
        | TopDecl::Oracle { body, .. }
        | TopDecl::Stub { body, .. }
        | TopDecl::Assumption { body, .. }
        | TopDecl::Test { body, .. }
        | TopDecl::Property { body, .. }
        | TopDecl::Bench { body, .. }
        | TopDecl::Detector { body, .. }
        | TopDecl::AttackModel { body, .. }
        | TopDecl::Refine { body, .. } => {
            check_xor_stmts(body, &mut env, diags);
        }
        TopDecl::Scenario { attacks, steps, expects, .. } => {
            for atk in attacks {
                check_xor_stmts(&atk.node.body, &mut env, diags);
            }
            check_xor_stmts(steps, &mut env, diags);
            for e in expects {
                check_xor_expr(&e.node, e.span, &env, diags);
            }
        }
        TopDecl::Stmt(s) => {
            check_xor_stmt(s, Span::default(), &mut env, diags);
        }
        _ => {}
    }
}

fn check_xor_proto(
    stmts: &[Spanned<ProtoStmt>],
    env: &mut BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for item in stmts {
        match &item.node {
            ProtoStmt::State(fields) => {
                for (name, e) in fields {
                    if is_obvious_bits_expr(&e.node, env) {
                        env.insert(name.clone());
                    }
                    check_xor_expr(&e.node, e.span, env, diags);
                }
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => check_xor_proto(body, env, diags),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                check_xor_stmts(body, env, diags);
            }
            ProtoStmt::SendArrow { msg, .. } => check_xor_expr(&msg.node, msg.span, env, diags),
            ProtoStmt::Stmt(s) => check_xor_stmt(s, item.span, env, diags),
        }
    }
}

fn check_xor_stmts(
    stmts: &[Spanned<Stmt>],
    env: &mut BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for s in stmts {
        check_xor_stmt(&s.node, s.span, env, diags);
    }
}

fn check_xor_stmt(
    stmt: &Stmt,
    span: Span,
    env: &mut BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match stmt {
        Stmt::Assign { pattern, ty, value } => {
            check_xor_expr(&value.node, value.span, env, diags);
            let is_bits = ty.as_ref().is_some_and(is_bit_level_type)
                || is_obvious_bits_expr(&value.node, env);
            if is_bits {
                if let Pattern::Ident(name) = pattern {
                    env.insert(name.clone());
                }
            }
        }
        Stmt::Sample { dist, .. } => check_xor_expr(&dist.node, dist.span, env, diags),
        Stmt::Recv { source, .. } => check_xor_expr(&source.node, source.span, env, diags),
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            check_xor_expr(&cond.node, cond.span, env, diags);
        }
        Stmt::Print(xs) | Stmt::Log(xs) => {
            for x in xs {
                check_xor_expr(&x.node, x.span, env, diags);
            }
        }
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
            check_xor_expr(&e.node, e.span, env, diags);
        }
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            check_xor_expr(&msg.node, msg.span, env, diags);
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
            check_xor_expr(&e.node, e.span, env, diags);
        }
        Stmt::For { iter, body, .. } => {
            check_xor_expr(&iter.node, iter.span, env, diags);
            check_xor_stmts(body, env, diags);
        }
        Stmt::While { cond, body, .. } => {
            check_xor_expr(&cond.node, cond.span, env, diags);
            check_xor_stmts(body, env, diags);
        }
        Stmt::Loop { body } => check_xor_stmts(body, env, diags),
        Stmt::If { cond, then_branch, else_branch } => {
            check_xor_expr(&cond.node, cond.span, env, diags);
            check_xor_stmts(then_branch, env, diags);
            if let Some(eb) = else_branch {
                check_xor_stmts(eb, env, diags);
            }
        }
        Stmt::Match { scrutinee, arms } => {
            check_xor_expr(&scrutinee.node, scrutinee.span, env, diags);
            for (_, body) in arms {
                check_xor_stmts(body, env, diags);
            }
        }
        _ => {
            let _ = span;
        }
    }
}

fn check_xor_expr(
    expr: &Expr,
    span: Span,
    env: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match expr {
        Expr::Binary { op: BinOp::Pow, lhs, rhs } => {
            if is_obvious_bits_expr(&lhs.node, env) || is_obvious_bits_expr(&rhs.node, env) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_SYN_AMBIGUOUS_XOR",
                        OvenVerdict::Raw,
                        span,
                        format!(
                            "operator '^' is exponentiation, not bitwise XOR, on bit-level operands '{} ^ {}'",
                            format_expr(&lhs.node),
                            format_expr(&rhs.node)
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!(
                        "Use 'xor' instead: '{} xor {}'.",
                        format_expr(&lhs.node),
                        format_expr(&rhs.node)
                    )),
                );
            }
            check_xor_expr(&lhs.node, lhs.span, env, diags);
            check_xor_expr(&rhs.node, rhs.span, env, diags);
        }
        Expr::Binary { lhs, rhs, .. } => {
            check_xor_expr(&lhs.node, lhs.span, env, diags);
            check_xor_expr(&rhs.node, rhs.span, env, diags);
        }
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => check_xor_expr(&expr.node, expr.span, env, diags),
        Expr::Call { callee, args, .. } => {
            check_xor_expr(&callee.node, callee.span, env, diags);
            for a in args {
                check_xor_expr(&a.value.node, a.value.span, env, diags);
            }
        }
        Expr::Lambda { params, body } => {
            let mut local = env.clone();
            for p in params {
                if p.ty.as_ref().is_some_and(is_bit_level_type) {
                    local.insert(p.name.clone());
                }
            }
            match body {
                LambdaBody::Expr(e) => check_xor_expr(&e.node, e.span, &local, diags),
                LambdaBody::Block(stmts) => check_xor_stmts(stmts, &mut local, diags),
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                check_xor_expr(&x.node, x.span, env, diags);
            }
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            check_xor_expr(&cond.node, cond.span, env, diags);
            check_xor_expr(&then_expr.node, then_expr.span, env, diags);
            check_xor_expr(&else_expr.node, else_expr.span, env, diags);
        }
        _ => {}
    }
}

fn is_obvious_bits_expr(expr: &Expr, env: &BTreeSet<String>) -> bool {
    match expr {
        Expr::Bits { .. } | Expr::HexBytes(_) => true,
        Expr::Ident(s) => env.contains(s),
        Expr::Call { callee, .. } => matches!(
            callee_base_name(&callee.node),
            Some("Bits" | "Byte" | "Hex" | "Word" | "Bytes")
        ),
        Expr::Binary { op: BinOp::Xor | BinOp::BitAnd | BinOp::BitOr | BinOp::Concat | BinOp::RotL | BinOp::RotR | BinOp::Shl | BinOp::Shr, lhs, rhs } => {
            is_obvious_bits_expr(&lhs.node, env) || is_obvious_bits_expr(&rhs.node, env)
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// 2. E_PROOF_IMPURE_IO
// ---------------------------------------------------------------------------

fn collect_proof_referenced_fns(decls: &[&Spanned<TopDecl>]) -> BTreeSet<String> {
    let mut fn_deps: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut roots = BTreeSet::new();

    for decl in decls {
        match &decl.node {
            TopDecl::Fn { name, body, .. } => {
                let mut refs = BTreeSet::new();
                collect_stmts_idents(body, &mut refs);
                fn_deps.insert(name.clone(), refs);
            }
            TopDecl::Theorem { headers, proof, refine, .. } => {
                if let Some(c) = &headers.claim {
                    collect_expr_idents(&c.node, &mut roots);
                }
                if let Some(b) = &headers.bound {
                    collect_expr_idents(&b.node, &mut roots);
                }
                for r in &headers.requires {
                    collect_expr_idents(&r.node, &mut roots);
                }
                for a in &headers.assuming {
                    collect_expr_idents(&a.node, &mut roots);
                }
                collect_proof_idents(proof, &mut roots);
                collect_stmts_idents(refine, &mut roots);
            }
            TopDecl::Lemma { headers, proof, .. } => {
                if let Some(c) = &headers.claim {
                    collect_expr_idents(&c.node, &mut roots);
                }
                if let Some(b) = &headers.bound {
                    collect_expr_idents(&b.node, &mut roots);
                }
                collect_proof_idents(proof, &mut roots);
            }
            TopDecl::Protocol { body, .. } | TopDecl::Functionality { body, .. } => {
                collect_proto_idents(body, &mut roots);
            }
            TopDecl::Game { body, patches, .. } => {
                collect_stmts_idents(body, &mut roots);
                for p in patches {
                    match &p.node {
                        GamePatch::Replace { target, replacement } => {
                            collect_expr_idents(&target.node, &mut roots);
                            collect_expr_idents(&replacement.node, &mut roots);
                        }
                        GamePatch::OnHandler { body, .. } => collect_stmts_idents(body, &mut roots),
                        GamePatch::Stmt(s) => collect_stmt_idents(s, &mut roots),
                    }
                }
            }
            TopDecl::Reduction { assumption, body, methods, .. } => {
                if let Some(a) = assumption {
                    collect_expr_idents(&a.node, &mut roots);
                }
                collect_stmts_idents(body, &mut roots);
                for m in methods {
                    if let TopDecl::Fn { body: mbody, .. } = &m.node {
                        collect_stmts_idents(mbody, &mut roots);
                    }
                }
            }
            _ => {}
        }
    }

    // BFS transitive closure over fn_deps.
    let mut visited = BTreeSet::new();
    let mut stack: Vec<String> = roots.into_iter().filter(|r| fn_deps.contains_key(r)).collect();
    while let Some(name) = stack.pop() {
        if visited.insert(name.clone()) {
            if let Some(deps) = fn_deps.get(&name) {
                for d in deps {
                    if fn_deps.contains_key(d) && !visited.contains(d) {
                        stack.push(d.clone());
                    }
                }
            }
        }
    }
    visited
}

fn collect_proof_idents(items: &[Spanned<ProofItem>], out: &mut BTreeSet<String>) {
    for item in items {
        match &item.node {
            ProofItem::Case { using, body, .. } => {
                if let Some(u) = using {
                    collect_expr_idents(&u.node, out);
                }
                collect_proof_idents(body, out);
            }
            ProofItem::Game { patches, body, .. } => {
                collect_stmts_idents(body, out);
                for p in patches {
                    match &p.node {
                        GamePatch::Replace { target, replacement } => {
                            collect_expr_idents(&target.node, out);
                            collect_expr_idents(&replacement.node, out);
                        }
                        GamePatch::OnHandler { body, .. } => collect_stmts_idents(body, out),
                        GamePatch::Stmt(s) => collect_stmt_idents(s, out),
                    }
                }
            }
            ProofItem::HopChain { start, hops } => {
                collect_expr_idents(&start.node, out);
                for h in hops {
                    collect_expr_idents(&h.target.node, out);
                    for a in &h.strategy.args {
                        collect_expr_idents(&a.node, out);
                    }
                    if let Some(l) = &h.loss {
                        collect_expr_idents(&l.node, out);
                    }
                }
            }
            ProofItem::ByStrategy(strat) => {
                for a in &strat.args {
                    collect_expr_idents(&a.node, out);
                }
            }
            ProofItem::CheckBound { lhs, rhs } => {
                collect_expr_idents(&lhs.node, out);
                collect_expr_idents(&rhs.node, out);
            }
            ProofItem::Stmt(s) => collect_stmt_idents(s, out),
        }
    }
}

fn collect_proto_idents(stmts: &[Spanned<ProtoStmt>], out: &mut BTreeSet<String>) {
    for item in stmts {
        match &item.node {
            ProtoStmt::State(fields) => {
                for (_, e) in fields {
                    collect_expr_idents(&e.node, out);
                }
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_proto_idents(body, out),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                collect_stmts_idents(body, out);
            }
            ProtoStmt::SendArrow { msg, .. } => collect_expr_idents(&msg.node, out),
            ProtoStmt::Stmt(s) => collect_stmt_idents(s, out),
        }
    }
}

fn check_impure_io_proto(stmts: &[Spanned<ProtoStmt>], diags: &mut Vec<DiagnosticEnvelope>) {
    for item in stmts {
        match &item.node {
            ProtoStmt::State(fields) => {
                for (_, e) in fields {
                    check_impure_io_expr(&e.node, e.span, diags);
                }
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => check_impure_io_proto(body, diags),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                check_impure_io_stmts(body, diags);
            }
            ProtoStmt::SendArrow { msg, .. } => check_impure_io_expr(&msg.node, msg.span, diags),
            ProtoStmt::Stmt(s) => check_impure_io_stmt(s, item.span, diags),
        }
    }
}

fn check_impure_io_proof(items: &[Spanned<ProofItem>], diags: &mut Vec<DiagnosticEnvelope>) {
    for item in items {
        match &item.node {
            ProofItem::Case { body, .. } => check_impure_io_proof(body, diags),
            ProofItem::Game { body, .. } => check_impure_io_stmts(body, diags),
            ProofItem::Stmt(s) => check_impure_io_stmt(s, item.span, diags),
            _ => {}
        }
    }
}

fn check_impure_io_stmts(stmts: &[Spanned<Stmt>], diags: &mut Vec<DiagnosticEnvelope>) {
    for s in stmts {
        check_impure_io_stmt(&s.node, s.span, diags);
    }
}

fn check_impure_io_stmt(stmt: &Stmt, span: Span, diags: &mut Vec<DiagnosticEnvelope>) {
    match stmt {
        Stmt::Assign { value, .. } => check_impure_io_expr(&value.node, value.span, diags),
        Stmt::Sample { dist, .. } => check_impure_io_expr(&dist.node, dist.span, diags),
        Stmt::Recv { source, .. } => check_impure_io_expr(&source.node, source.span, diags),
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            check_impure_io_expr(&cond.node, cond.span, diags);
        }
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
            check_impure_io_expr(&e.node, e.span, diags);
        }
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            check_impure_io_expr(&msg.node, msg.span, diags);
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
            check_impure_io_expr(&e.node, e.span, diags);
        }
        Stmt::For { iter, body, .. } => {
            check_impure_io_expr(&iter.node, iter.span, diags);
            check_impure_io_stmts(body, diags);
        }
        Stmt::While { cond, body, .. } => {
            check_impure_io_expr(&cond.node, cond.span, diags);
            check_impure_io_stmts(body, diags);
        }
        Stmt::Loop { body } => check_impure_io_stmts(body, diags),
        Stmt::If { cond, then_branch, else_branch } => {
            check_impure_io_expr(&cond.node, cond.span, diags);
            check_impure_io_stmts(then_branch, diags);
            if let Some(eb) = else_branch {
                check_impure_io_stmts(eb, diags);
            }
        }
        Stmt::Match { scrutinee, arms } => {
            check_impure_io_expr(&scrutinee.node, scrutinee.span, diags);
            for (_, body) in arms {
                check_impure_io_stmts(body, diags);
            }
        }
        Stmt::Print(xs) | Stmt::Log(xs) => {
            for x in xs {
                check_impure_io_expr(&x.node, x.span, diags);
            }
        }
        _ => {
            let _ = span;
        }
    }
}

fn check_impure_io_expr(expr: &Expr, span: Span, diags: &mut Vec<DiagnosticEnvelope>) {
    match expr {
        Expr::Call { callee, using, args } => {
            if is_io_expr(&callee.node) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROOF_IMPURE_IO",
                        OvenVerdict::Raw,
                        span,
                        format!(
                            "external I/O call '{}' is forbidden inside a protocol, functionality, game, or proof-referenced function",
                            format_expr(&callee.node)
                        ),
                    )
                    .with_cause(BurnCause::ImpureIoInProof)
                    .with_repair("Move external I/O (std.io / io.*) into a test, property, bench, scenario, or top-level script."),
                );
            }
            for (_, e) in using {
                check_impure_io_expr(&e.node, e.span, diags);
            }
            for a in args {
                check_impure_io_expr(&a.value.node, a.value.span, diags);
            }
        }
        Expr::Unary { expr, .. } | Expr::InlineSample(expr) | Expr::Card(expr) | Expr::Prob(expr) => {
            check_impure_io_expr(&expr.node, expr.span, diags);
        }
        Expr::Binary { lhs, rhs, .. } => {
            check_impure_io_expr(&lhs.node, lhs.span, diags);
            check_impure_io_expr(&rhs.node, rhs.span, diags);
        }
        Expr::Lambda { body: LambdaBody::Expr(e), .. } => {
            check_impure_io_expr(&e.node, e.span, diags);
        }
        Expr::Lambda { body: LambdaBody::Block(stmts), .. } => {
            check_impure_io_stmts(stmts, diags);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                check_impure_io_expr(&x.node, x.span, diags);
            }
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            check_impure_io_expr(&cond.node, cond.span, diags);
            check_impure_io_expr(&then_expr.node, then_expr.span, diags);
            check_impure_io_expr(&else_expr.node, else_expr.span, diags);
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// 3. Constant-Time Static Analysis
//    (E_TYPE_SECRET_BRANCH, E_TYPE_SECRET_INDEX, E_TYPE_SECRET_VARTIME_OP)
// ---------------------------------------------------------------------------

struct FnDeclRef<'a> {
    attrs: &'a [Attr],
    params: &'a [Param],
    ret: &'a Option<TypeExpr>,
    body: &'a [Spanned<Stmt>],
}

#[derive(Default, Clone)]
struct FnSecretSummary {
    always_returns_secret: bool,
    propagates_params: BTreeSet<usize>,
}

#[derive(Clone, Default)]
struct SecretState {
    tainted: BTreeSet<String>,
    declassified: BTreeSet<String>,
}

impl SecretState {
    fn mark_secret(&mut self, name: String) {
        self.declassified.remove(&name);
        self.tainted.insert(name);
    }

    fn mark_public(&mut self, name: &str) {
        self.tainted.remove(name);
        self.declassified.insert(name.to_string());
    }

    fn is_ident_secret(&self, name: &str) -> bool {
        if self.tainted.contains(name) {
            return true;
        }
        if self.declassified.contains(name) {
            return false;
        }
        is_secret_ident(name)
    }

    fn union_from(&mut self, other: SecretState) {
        for t in other.tainted {
            self.declassified.remove(&t);
            self.tainted.insert(t);
        }
    }
}

fn is_secret_type(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { path, args } => {
            let head = path.last().map(|s| s.as_str()).unwrap_or("");
            if head == "Secret" || head.starts_with("Secret<") {
                return true;
            }
            args.iter().any(type_arg_is_secret)
        }
        TypeExpr::Array { elem, .. } => is_secret_type(elem),
        TypeExpr::Tuple(xs) => xs.iter().any(is_secret_type),
        TypeExpr::Share { .. } => true,
        _ => false,
    }
}

fn type_arg_is_secret(arg: &TypeArg) -> bool {
    match arg {
        TypeArg::Type(t) => is_secret_type(t),
        TypeArg::Named { value, .. } => type_arg_is_secret(value),
        TypeArg::Expr(_) | TypeArg::Star => false,
    }
}

fn is_secret_param(p: &Param) -> bool {
    is_secret_ident(&p.name) || p.ty.as_ref().is_some_and(is_secret_type)
}

fn is_secret_ident(name: &str) -> bool {
    let low = name.to_lowercase();
    if matches!(
        low.as_str(),
        "pk" | "vk" | "pubkey" | "public_key" | "key_len" | "key_size"
    ) {
        return false;
    }
    if matches!(low.as_str(), "secret" | "sk" | "key") {
        return true;
    }
    low.split('_')
        .any(|tok| matches!(tok, "secret" | "sk" | "key"))
        && !low.contains("pub")
        && !low.ends_with("_len")
        && !low.ends_with("_size")
}

fn build_fn_secret_summaries(
    fn_map: &BTreeMap<String, FnDeclRef<'_>>,
) -> BTreeMap<String, FnSecretSummary> {
    let mut summaries: BTreeMap<String, FnSecretSummary> = BTreeMap::new();
    for (name, f) in fn_map {
        let mut s = FnSecretSummary::default();
        if has_secret_attr(f.attrs) || f.ret.as_ref().is_some_and(is_secret_type) {
            s.always_returns_secret = true;
        }
        summaries.insert(name.clone(), s);
    }

    // Fixed-point propagation across interprocedural calls (converges quickly for DAGs/cycles).
    for _ in 0..8 {
        let mut changed = false;
        let prev = summaries.clone();
        for (name, f) in fn_map {
            let Some(entry) = summaries.get_mut(name) else {
                continue;
            };
            // 1. Check whether body returns secret even with no extra tainted arguments
            if !entry.always_returns_secret {
                let mut st = SecretState::default();
                for p in f.params {
                    if is_secret_param(p) {
                        st.mark_secret(p.name.clone());
                    }
                }
                if stmts_return_secret(f.body, &mut st, &prev) {
                    entry.always_returns_secret = true;
                    changed = true;
                }
            }
            // 2. Check parameter-to-return taint propagation for each parameter index
            for (idx, param) in f.params.iter().enumerate() {
                if entry.propagates_params.contains(&idx) {
                    continue;
                }
                let mut st = SecretState::default();
                for p in f.params {
                    if is_secret_param(p) {
                        st.mark_secret(p.name.clone());
                    }
                }
                st.mark_secret(param.name.clone());
                if stmts_return_secret(f.body, &mut st, &prev) {
                    entry.propagates_params.insert(idx);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    summaries
}

fn stmts_return_secret(
    stmts: &[Spanned<Stmt>],
    state: &mut SecretState,
    summaries: &BTreeMap<String, FnSecretSummary>,
) -> bool {
    let mut returns_secret = false;
    for (idx, item) in stmts.iter().enumerate() {
        let is_last = idx + 1 == stmts.len();
        match &item.node {
            Stmt::Assign { pattern, ty, value } => {
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                let is_declassified = callee_base_name_of_call(&value.node) == Some("declassify")
                    && !ty.as_ref().is_some_and(is_secret_type);
                if is_declassified {
                    for b in &bound {
                        state.mark_public(b);
                    }
                } else if ty.as_ref().is_some_and(is_secret_type)
                    || expr_uses_secret(&value.node, state, summaries).is_some()
                {
                    for b in bound {
                        state.mark_secret(b);
                    }
                } else {
                    for b in &bound {
                        state.mark_public(b);
                    }
                }
            }
            Stmt::Return(Some(e)) | Stmt::Output(e) | Stmt::Yield(e) => {
                if expr_uses_secret(&e.node, state, summaries).is_some() {
                    returns_secret = true;
                }
            }
            Stmt::Expr(e) if is_last => {
                if expr_uses_secret(&e.node, state, summaries).is_some() {
                    returns_secret = true;
                }
            }
            Stmt::If { then_branch, else_branch, .. } => {
                let mut then_st = state.clone();
                if stmts_return_secret(then_branch, &mut then_st, summaries) {
                    returns_secret = true;
                }
                if let Some(eb) = else_branch {
                    let mut else_st = state.clone();
                    if stmts_return_secret(eb, &mut else_st, summaries) {
                        returns_secret = true;
                    }
                    state.union_from(then_st);
                    state.union_from(else_st);
                } else {
                    state.union_from(then_st);
                }
            }
            Stmt::While { body, .. } | Stmt::For { body, .. } | Stmt::Loop { body } => {
                if stmts_return_secret(body, state, summaries) {
                    returns_secret = true;
                }
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    let mut arm_st = state.clone();
                    if stmts_return_secret(body, &mut arm_st, summaries) {
                        returns_secret = true;
                    }
                    state.union_from(arm_st);
                }
            }
            _ => {}
        }
    }
    returns_secret
}

fn check_constant_time_decls(decls: &[&Spanned<TopDecl>], diags: &mut Vec<DiagnosticEnvelope>) {
    let mut fn_map: BTreeMap<String, FnDeclRef<'_>> = BTreeMap::new();
    for decl in decls {
        if let TopDecl::Fn { attrs, name, params, ret, body, .. } = &decl.node {
            fn_map.insert(
                name.clone(),
                FnDeclRef {
                    attrs,
                    params,
                    ret,
                    body,
                },
            );
        }
    }
    let summaries = build_fn_secret_summaries(&fn_map);
    let mut checked_calls: BTreeSet<(String, Vec<bool>)> = BTreeSet::new();

    for decl in decls {
        match &decl.node {
            TopDecl::Fn { attrs, name, params, body, .. } if has_ct_attr(attrs) => {
                let mut state = SecretState::default();
                for p in params {
                    if is_secret_param(p) {
                        state.mark_secret(p.name.clone());
                    }
                }
                check_secret_branch_stmts(
                    name,
                    body,
                    &mut state,
                    &fn_map,
                    &summaries,
                    &mut checked_calls,
                    diags,
                );
            }
            TopDecl::SBox { attrs, name, param, body, .. }
                if has_ct_attr(attrs) && !body.is_empty() =>
            {
                let mut state = SecretState::default();
                if is_secret_param(param) {
                    state.mark_secret(param.name.clone());
                }
                check_secret_branch_stmts(
                    name,
                    body,
                    &mut state,
                    &fn_map,
                    &summaries,
                    &mut checked_calls,
                    diags,
                );
            }
            _ => {}
        }
    }
}

fn is_lattice_vartime_method(name: &str) -> bool {
    matches!(
        name,
        "lll"
            | "lll_with_transform"
            | "bkz"
            | "bkz_with_transform"
            | "svp"
            | "cvp_exact"
            | "hnf"
    )
}

fn expr_uses_secret(
    expr: &Expr,
    state: &SecretState,
    summaries: &BTreeMap<String, FnSecretSummary>,
) -> Option<String> {
    match expr {
        Expr::Call { callee, args, .. } => {
            let cname = callee_base_name(&callee.node);
            if matches!(cname, Some("declassify")) {
                return None;
            }
            if matches!(cname, Some("Secret")) {
                return Some("Secret(...)".to_string());
            }
            if let Some(fn_name) = cname {
                if let Some(summary) = summaries.get(fn_name) {
                    if summary.always_returns_secret {
                        return Some(format!("{fn_name}(...)"));
                    }
                    for (idx, a) in args.iter().enumerate() {
                        if summary.propagates_params.contains(&idx) {
                            if let Some(s) = expr_uses_secret(&a.value.node, state, summaries) {
                                return Some(s);
                            }
                        }
                    }
                    return None;
                }
            }
            if let Expr::Field { base, .. } = &callee.node {
                if let Some(s) = expr_uses_secret(&base.node, state, summaries) {
                    return Some(s);
                }
            }
            for a in args {
                if let Some(s) = expr_uses_secret(&a.value.node, state, summaries) {
                    return Some(s);
                }
            }
            None
        }
        Expr::Ident(name) => {
            if state.is_ident_secret(name) {
                Some(name.clone())
            } else {
                None
            }
        }
        Expr::Unary { expr, .. }
        | Expr::Card(expr)
        | Expr::InlineSample(expr)
        | Expr::Prob(expr) => expr_uses_secret(&expr.node, state, summaries),
        Expr::Binary { lhs, rhs, .. } => expr_uses_secret(&lhs.node, state, summaries)
            .or_else(|| expr_uses_secret(&rhs.node, state, summaries)),
        Expr::Field { base, .. } => expr_uses_secret(&base.node, state, summaries),
        Expr::Index { base, index } => expr_uses_secret(&base.node, state, summaries)
            .or_else(|| expr_uses_secret(&index.node, state, summaries)),
        Expr::Slice { base, start, end } => expr_uses_secret(&base.node, state, summaries)
            .or_else(|| {
                start
                    .as_deref()
                    .and_then(|s| expr_uses_secret(&s.node, state, summaries))
            })
            .or_else(|| {
                end.as_deref()
                    .and_then(|e| expr_uses_secret(&e.node, state, summaries))
            }),
        Expr::Range { start, end, .. } => expr_uses_secret(&start.node, state, summaries)
            .or_else(|| expr_uses_secret(&end.node, state, summaries)),
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => xs
            .iter()
            .find_map(|x| expr_uses_secret(&x.node, state, summaries)),
        Expr::Map(pairs) => pairs.iter().find_map(|(k, v)| {
            expr_uses_secret(&k.node, state, summaries)
                .or_else(|| expr_uses_secret(&v.node, state, summaries))
        }),
        Expr::IfExpr { cond, then_expr, else_expr } => {
            expr_uses_secret(&cond.node, state, summaries)
                .or_else(|| expr_uses_secret(&then_expr.node, state, summaries))
                .or_else(|| expr_uses_secret(&else_expr.node, state, summaries))
        }
        Expr::ListComp { elem, iter, filter, .. } | Expr::SetComp { elem, iter, filter, .. } => {
            expr_uses_secret(&elem.node, state, summaries)
                .or_else(|| expr_uses_secret(&iter.node, state, summaries))
                .or_else(|| {
                    filter
                        .as_deref()
                        .and_then(|f| expr_uses_secret(&f.node, state, summaries))
                })
        }
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn check_ct_expr(
    fn_name: &str,
    expr: &Expr,
    span: Span,
    state: &SecretState,
    fn_map: &BTreeMap<String, FnDeclRef<'_>>,
    summaries: &BTreeMap<String, FnSecretSummary>,
    checked_calls: &mut BTreeSet<(String, Vec<bool>)>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match expr {
        Expr::IfExpr { cond, then_expr, else_expr } => {
            if let Some(sec) = expr_uses_secret(&cond.node, state, summaries) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_SECRET_BRANCH",
                        OvenVerdict::Raw,
                        cond.span,
                        format!(
                            "secret value '{sec}' used in inline if-expression condition inside [constant_time] fn '{fn_name}' without declassify"
                        ),
                    )
                    .with_cause(BurnCause::SecretEscape)
                    .with_repair("Replace the conditional expression with a constant-time select/mux, or explicitly wrap the condition with declassify(...)."),
                );
            }
            check_ct_expr(fn_name, &cond.node, cond.span, state, fn_map, summaries, checked_calls, diags);
            check_ct_expr(fn_name, &then_expr.node, then_expr.span, state, fn_map, summaries, checked_calls, diags);
            check_ct_expr(fn_name, &else_expr.node, else_expr.span, state, fn_map, summaries, checked_calls, diags);
        }
        Expr::Index { base, index } => {
            if let Some(sec) = expr_uses_secret(&index.node, state, summaries) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_SECRET_INDEX",
                        OvenVerdict::Raw,
                        index.span,
                        format!(
                            "secret value '{sec}' used as array/table index inside [constant_time] fn '{fn_name}' without declassify"
                        ),
                    )
                    .with_cause(BurnCause::SecretEscape)
                    .with_repair("Replace secret-indexed lookup with a constant-time linear scan using ct_select, or explicitly wrap the index with declassify(...)."),
                );
            }
            check_ct_expr(fn_name, &base.node, base.span, state, fn_map, summaries, checked_calls, diags);
            check_ct_expr(fn_name, &index.node, index.span, state, fn_map, summaries, checked_calls, diags);
        }
        Expr::Slice { base, start, end } => {
            if let Some(s) = start {
                if let Some(sec) = expr_uses_secret(&s.node, state, summaries) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_SECRET_INDEX",
                            OvenVerdict::Raw,
                            s.span,
                            format!(
                                "secret value '{sec}' used as slice start index inside [constant_time] fn '{fn_name}' without declassify"
                            ),
                        )
                        .with_cause(BurnCause::SecretEscape)
                        .with_repair("Use public slice bounds or explicitly wrap the index with declassify(...)."),
                    );
                }
                check_ct_expr(fn_name, &s.node, s.span, state, fn_map, summaries, checked_calls, diags);
            }
            if let Some(e) = end {
                if let Some(sec) = expr_uses_secret(&e.node, state, summaries) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_SECRET_INDEX",
                            OvenVerdict::Raw,
                            e.span,
                            format!(
                                "secret value '{sec}' used as slice end index inside [constant_time] fn '{fn_name}' without declassify"
                            ),
                        )
                        .with_cause(BurnCause::SecretEscape)
                        .with_repair("Use public slice bounds or explicitly wrap the index with declassify(...)."),
                    );
                }
                check_ct_expr(fn_name, &e.node, e.span, state, fn_map, summaries, checked_calls, diags);
            }
            check_ct_expr(fn_name, &base.node, base.span, state, fn_map, summaries, checked_calls, diags);
        }
        Expr::Binary { op, lhs, rhs } => {
            if matches!(op, BinOp::Div | BinOp::Mod) {
                if let Some(sec) = expr_uses_secret(&lhs.node, state, summaries)
                    .or_else(|| expr_uses_secret(&rhs.node, state, summaries))
                {
                    let op_sym = if *op == BinOp::Div { "/" } else { "%" };
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_SECRET_VARTIME_OP",
                            OvenVerdict::Raw,
                            span,
                            format!(
                                "secret value '{sec}' used in variable-time operator '{op_sym}' inside [constant_time] fn '{fn_name}' without declassify"
                            ),
                        )
                        .with_cause(BurnCause::SecretEscape)
                        .with_repair("Replace hardware '/' or '%' on secret operands with Barrett/Montgomery reduction or constant-time shifts, or explicitly wrap with declassify(...)."),
                    );
                }
            }
            check_ct_expr(fn_name, &lhs.node, lhs.span, state, fn_map, summaries, checked_calls, diags);
            check_ct_expr(fn_name, &rhs.node, rhs.span, state, fn_map, summaries, checked_calls, diags);
        }
        Expr::Call { callee, using, args } => {
            // Variable-time lattice reduction / SVP / CVP / HNF operations on secret-tainted
            // receivers or arguments are forbidden inside @constant_time functions.
            let lattice_op: Option<(String, Option<String>)> = match &callee.node {
                Expr::Field { base, field } if is_lattice_vartime_method(field) => {
                    let sec = expr_uses_secret(&base.node, state, summaries)
                        .or_else(|| {
                            args.iter()
                                .find_map(|a| expr_uses_secret(&a.value.node, state, summaries))
                        })
                        .or_else(|| {
                            using
                                .iter()
                                .find_map(|(_, u)| expr_uses_secret(&u.node, state, summaries))
                        });
                    let op_label = match &base.node {
                        Expr::Ident(owner) if owner == "Lattice" => format!("Lattice.{field}()"),
                        _ => format!(".{field}()"),
                    };
                    Some((op_label, sec))
                }
                Expr::Ident(name) if is_lattice_vartime_method(name) => {
                    let sec = args
                        .iter()
                        .find_map(|a| expr_uses_secret(&a.value.node, state, summaries))
                        .or_else(|| {
                            using
                                .iter()
                                .find_map(|(_, u)| expr_uses_secret(&u.node, state, summaries))
                        });
                    Some((format!("{name}()"), sec))
                }
                _ => None,
            };
            if let Some((op_label, Some(sec))) = lattice_op {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_SECRET_VARTIME_OP",
                        OvenVerdict::Raw,
                        span,
                        format!(
                            "secret value '{sec}' used in variable-time lattice operation '{op_label}' inside [constant_time] fn '{fn_name}' without declassify"
                        ),
                    )
                    .with_cause(BurnCause::SecretEscape)
                    .with_repair("Lattice reduction (LLL/BKZ/HNF) and exact SVP/CVP enumeration are inherently data-dependent variable-time operations whose iteration counts and branch decisions leak secret basis or target geometry. Run lattice reduction only on public data, move it outside @constant_time, or explicitly wrap the operand with declassify(...)."),
                );
            }

            check_ct_expr(fn_name, &callee.node, callee.span, state, fn_map, summaries, checked_calls, diags);
            for (_, u) in using {
                check_ct_expr(fn_name, &u.node, u.span, state, fn_map, summaries, checked_calls, diags);
            }
            for a in args {
                check_ct_expr(fn_name, &a.value.node, a.value.span, state, fn_map, summaries, checked_calls, diags);
            }
            // Interprocedural propagation: if a @constant_time fn invokes a helper with secret args,
            // verify the helper body under those tainted parameters as well.
            if let Some(callee_name) = callee_base_name(&callee.node) {
                if callee_name != "declassify" {
                    if let Some(callee_fn) = fn_map.get(callee_name) {
                        let arg_taints: Vec<bool> = callee_fn
                            .params
                            .iter()
                            .enumerate()
                            .map(|(i, p)| {
                                is_secret_param(p)
                                    || args.get(i).is_some_and(|a| {
                                        expr_uses_secret(&a.value.node, state, summaries).is_some()
                                    })
                            })
                            .collect();
                        if arg_taints.iter().any(|&t| t)
                            && checked_calls.insert((callee_name.to_string(), arg_taints.clone()))
                        {
                            let mut callee_state = SecretState::default();
                            for (p, &is_t) in callee_fn.params.iter().zip(arg_taints.iter()) {
                                if is_t {
                                    callee_state.mark_secret(p.name.clone());
                                }
                            }
                            check_secret_branch_stmts(
                                callee_name,
                                callee_fn.body,
                                &mut callee_state,
                                fn_map,
                                summaries,
                                checked_calls,
                                diags,
                            );
                        }
                    }
                }
            }
        }
        Expr::Unary { expr, .. }
        | Expr::Card(expr)
        | Expr::InlineSample(expr)
        | Expr::Prob(expr) => {
            check_ct_expr(fn_name, &expr.node, expr.span, state, fn_map, summaries, checked_calls, diags);
        }
        Expr::Field { base, .. } => {
            check_ct_expr(fn_name, &base.node, base.span, state, fn_map, summaries, checked_calls, diags);
        }
        Expr::Range { start, end, .. } => {
            check_ct_expr(fn_name, &start.node, start.span, state, fn_map, summaries, checked_calls, diags);
            check_ct_expr(fn_name, &end.node, end.span, state, fn_map, summaries, checked_calls, diags);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                check_ct_expr(fn_name, &x.node, x.span, state, fn_map, summaries, checked_calls, diags);
            }
        }
        Expr::Map(pairs) => {
            for (k, v) in pairs {
                check_ct_expr(fn_name, &k.node, k.span, state, fn_map, summaries, checked_calls, diags);
                check_ct_expr(fn_name, &v.node, v.span, state, fn_map, summaries, checked_calls, diags);
            }
        }
        Expr::ListComp { elem, iter, filter, .. } | Expr::SetComp { elem, iter, filter, .. } => {
            check_ct_expr(fn_name, &iter.node, iter.span, state, fn_map, summaries, checked_calls, diags);
            if let Some(f) = filter {
                if let Some(sec) = expr_uses_secret(&f.node, state, summaries) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_SECRET_BRANCH",
                            OvenVerdict::Raw,
                            f.span,
                            format!(
                                "secret value '{sec}' used in comprehension filter inside [constant_time] fn '{fn_name}' without declassify"
                            ),
                        )
                        .with_cause(BurnCause::SecretEscape)
                        .with_repair("Avoid secret-dependent comprehension filters or wrap with declassify(...)."),
                    );
                }
                check_ct_expr(fn_name, &f.node, f.span, state, fn_map, summaries, checked_calls, diags);
            }
            check_ct_expr(fn_name, &elem.node, elem.span, state, fn_map, summaries, checked_calls, diags);
        }
        Expr::Lambda { params, body } => {
            let mut lam_state = state.clone();
            for p in params {
                if is_secret_param(p) {
                    lam_state.mark_secret(p.name.clone());
                }
            }
            match body {
                LambdaBody::Expr(e) => {
                    check_ct_expr(fn_name, &e.node, e.span, &lam_state, fn_map, summaries, checked_calls, diags);
                }
                LambdaBody::Block(stmts) => {
                    check_secret_branch_stmts(
                        fn_name,
                        stmts,
                        &mut lam_state,
                        fn_map,
                        summaries,
                        checked_calls,
                        diags,
                    );
                }
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn check_ct_pattern(
    fn_name: &str,
    pattern: &Pattern,
    state: &SecretState,
    fn_map: &BTreeMap<String, FnDeclRef<'_>>,
    summaries: &BTreeMap<String, FnSecretSummary>,
    checked_calls: &mut BTreeSet<(String, Vec<bool>)>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match pattern {
        Pattern::Index { index, .. } => {
            if let Some(sec) = expr_uses_secret(&index.node, state, summaries) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_SECRET_INDEX",
                        OvenVerdict::Raw,
                        index.span,
                        format!(
                            "secret value '{sec}' used as array/table write index inside [constant_time] fn '{fn_name}' without declassify"
                        ),
                    )
                    .with_cause(BurnCause::SecretEscape)
                    .with_repair("Replace secret-indexed write with a constant-time linear update using ct_select, or explicitly wrap the index with declassify(...)."),
                );
            }
            check_ct_expr(fn_name, &index.node, index.span, state, fn_map, summaries, checked_calls, diags);
        }
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                check_ct_pattern(fn_name, p, state, fn_map, summaries, checked_calls, diags);
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn check_secret_branch_stmts(
    fn_name: &str,
    stmts: &[Spanned<Stmt>],
    state: &mut SecretState,
    fn_map: &BTreeMap<String, FnDeclRef<'_>>,
    summaries: &BTreeMap<String, FnSecretSummary>,
    checked_calls: &mut BTreeSet<(String, Vec<bool>)>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for item in stmts {
        match &item.node {
            Stmt::Assign { pattern, ty, value } => {
                check_ct_pattern(fn_name, pattern, state, fn_map, summaries, checked_calls, diags);
                check_ct_expr(
                    fn_name,
                    &value.node,
                    value.span,
                    state,
                    fn_map,
                    summaries,
                    checked_calls,
                    diags,
                );
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                let is_declassified = callee_base_name_of_call(&value.node) == Some("declassify")
                    && !ty.as_ref().is_some_and(is_secret_type);
                if is_declassified {
                    for b in &bound {
                        state.mark_public(b);
                    }
                } else if ty.as_ref().is_some_and(is_secret_type)
                    || expr_uses_secret(&value.node, state, summaries).is_some()
                {
                    for b in bound {
                        state.mark_secret(b);
                    }
                } else {
                    for b in &bound {
                        state.mark_public(b);
                    }
                }
            }
            Stmt::If { cond, then_branch, else_branch } => {
                if let Some(sec) = expr_uses_secret(&cond.node, state, summaries) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_SECRET_BRANCH",
                            OvenVerdict::Raw,
                            cond.span,
                            format!(
                                "secret value '{sec}' used in branch condition inside [constant_time] fn '{fn_name}' without declassify"
                            ),
                        )
                        .with_cause(BurnCause::SecretEscape)
                        .with_repair("Replace the branch with a constant-time select/mux, or explicitly wrap the condition with declassify(...)."),
                    );
                }
                check_ct_expr(
                    fn_name,
                    &cond.node,
                    cond.span,
                    state,
                    fn_map,
                    summaries,
                    checked_calls,
                    diags,
                );
                let mut then_t = state.clone();
                check_secret_branch_stmts(
                    fn_name,
                    then_branch,
                    &mut then_t,
                    fn_map,
                    summaries,
                    checked_calls,
                    diags,
                );
                if let Some(eb) = else_branch {
                    let mut else_t = state.clone();
                    check_secret_branch_stmts(
                        fn_name,
                        eb,
                        &mut else_t,
                        fn_map,
                        summaries,
                        checked_calls,
                        diags,
                    );
                    state.union_from(then_t);
                    state.union_from(else_t);
                } else {
                    state.union_from(then_t);
                }
            }
            Stmt::While { cond, body, .. } => {
                if let Some(sec) = expr_uses_secret(&cond.node, state, summaries) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_SECRET_BRANCH",
                            OvenVerdict::Raw,
                            cond.span,
                            format!(
                                "secret value '{sec}' used in while condition inside [constant_time] fn '{fn_name}' without declassify"
                            ),
                        )
                        .with_cause(BurnCause::SecretEscape)
                        .with_repair("Use a fixed public loop bound or explicitly wrap with declassify(...)."),
                    );
                }
                check_ct_expr(
                    fn_name,
                    &cond.node,
                    cond.span,
                    state,
                    fn_map,
                    summaries,
                    checked_calls,
                    diags,
                );
                check_secret_branch_stmts(
                    fn_name,
                    body,
                    state,
                    fn_map,
                    summaries,
                    checked_calls,
                    diags,
                );
            }
            Stmt::For { iter, body, .. } => {
                if let Some(sec) = expr_uses_secret(&iter.node, state, summaries) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_SECRET_BRANCH",
                            OvenVerdict::Raw,
                            iter.span,
                            format!(
                                "secret value '{sec}' used in for-loop bound inside [constant_time] fn '{fn_name}' without declassify"
                            ),
                        )
                        .with_cause(BurnCause::SecretEscape)
                        .with_repair("Use a fixed public loop bound or explicitly wrap with declassify(...)."),
                    );
                }
                check_ct_expr(
                    fn_name,
                    &iter.node,
                    iter.span,
                    state,
                    fn_map,
                    summaries,
                    checked_calls,
                    diags,
                );
                check_secret_branch_stmts(
                    fn_name,
                    body,
                    state,
                    fn_map,
                    summaries,
                    checked_calls,
                    diags,
                );
            }
            Stmt::Loop { body } => {
                check_secret_branch_stmts(
                    fn_name,
                    body,
                    state,
                    fn_map,
                    summaries,
                    checked_calls,
                    diags,
                );
            }
            Stmt::Match { scrutinee, arms } => {
                if let Some(sec) = expr_uses_secret(&scrutinee.node, state, summaries) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_SECRET_BRANCH",
                            OvenVerdict::Raw,
                            scrutinee.span,
                            format!(
                                "secret value '{sec}' used in match scrutinee inside [constant_time] fn '{fn_name}' without declassify"
                            ),
                        )
                        .with_cause(BurnCause::SecretEscape)
                        .with_repair("Avoid secret-dependent match arms or wrap with declassify(...)."),
                    );
                }
                check_ct_expr(
                    fn_name,
                    &scrutinee.node,
                    scrutinee.span,
                    state,
                    fn_map,
                    summaries,
                    checked_calls,
                    diags,
                );
                for (_, body) in arms {
                    let mut arm_state = state.clone();
                    check_secret_branch_stmts(
                        fn_name,
                        body,
                        &mut arm_state,
                        fn_map,
                        summaries,
                        checked_calls,
                        diags,
                    );
                    state.union_from(arm_state);
                }
            }
            Stmt::Return(Some(e))
            | Stmt::Output(e)
            | Stmt::Yield(e)
            | Stmt::Expr(e)
            | Stmt::Break(Some(e)) => {
                check_ct_expr(
                    fn_name,
                    &e.node,
                    e.span,
                    state,
                    fn_map,
                    summaries,
                    checked_calls,
                    diags,
                );
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                check_ct_expr(
                    fn_name,
                    &cond.node,
                    cond.span,
                    state,
                    fn_map,
                    summaries,
                    checked_calls,
                    diags,
                );
            }
            Stmt::Sample { dist, .. } => {
                check_ct_expr(
                    fn_name,
                    &dist.node,
                    dist.span,
                    state,
                    fn_map,
                    summaries,
                    checked_calls,
                    diags,
                );
            }
            Stmt::Recv { source, .. } => {
                check_ct_expr(
                    fn_name,
                    &source.node,
                    source.span,
                    state,
                    fn_map,
                    summaries,
                    checked_calls,
                    diags,
                );
            }
            Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
                check_ct_expr(
                    fn_name,
                    &msg.node,
                    msg.span,
                    state,
                    fn_map,
                    summaries,
                    checked_calls,
                    diags,
                );
            }
            Stmt::Print(xs) | Stmt::Log(xs) => {
                for x in xs {
                    check_ct_expr(
                        fn_name,
                        &x.node,
                        x.span,
                        state,
                        fn_map,
                        summaries,
                        checked_calls,
                        diags,
                    );
                }
            }
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------------
// 4. Rigor-level admit checks
// ---------------------------------------------------------------------------

fn check_admits_in_proof(
    thm_name: &str,
    level: Level,
    proof: &[Spanned<ProofItem>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for item in proof {
        match &item.node {
            ProofItem::Case { body, .. } => check_admits_in_proof(thm_name, level, body, diags),
            ProofItem::HopChain { hops, .. } => {
                for step in hops {
                    if step.strategy.kind == "admit" {
                        emit_admit_diag(thm_name, level, item.span, &step.strategy.detail, diags);
                    }
                }
            }
            ProofItem::ByStrategy(strat) if strat.kind == "admit" => {
                emit_admit_diag(thm_name, level, item.span, &strat.detail, diags);
            }
            ProofItem::Stmt(Stmt::Expr(e))
                if callee_base_name_of_call(&e.node) == Some("admit") =>
            {
                emit_admit_diag(thm_name, level, e.span, "admit()", diags);
            }
            _ => {}
        }
    }
}

fn emit_admit_diag(
    thm_name: &str,
    level: Level,
    span: Span,
    detail: &str,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    if level == Level::L3 {
        diags.push(
            DiagnosticEnvelope::error(
                "E_L3_ADMIT_FORBIDDEN",
                OvenVerdict::Underbaked,
                span,
                format!("unproved admit '{detail}' in '{thm_name}' is forbidden at level L3"),
            )
            .with_cause(BurnCause::CapabilityGap)
            .with_repair("Discharge this hop using a sound strategy (egg, reduce, bad_event, stat_tvd, hybrid, or lean)."),
        );
    } else if level == Level::L2 {
        let mut d = DiagnosticEnvelope::warning(
            "W_ADMIT_HOP",
            span,
            format!("open admit '{detail}' in '{thm_name}' leaves proof outline PAR-BAKED"),
        );
        d.verdict_impact = OvenVerdict::ParBaked;
        diags.push(d);
    }
}

// ---------------------------------------------------------------------------
// 5. GPU Fallback check
// ---------------------------------------------------------------------------

fn is_gpu_hint(attrs: &[Attr]) -> bool {
    extract_device_hint(attrs).is_some_and(|h| h.eq_ignore_ascii_case("gpu"))
}

fn proto_has_stateful_loop_or_send(stmts: &[Spanned<ProtoStmt>]) -> bool {
    stmts.iter().any(|item| match &item.node {
        ProtoStmt::SendArrow { .. } => true,
        ProtoStmt::ManualRound { body, .. }
        | ProtoStmt::LoopRound { body, .. }
        | ProtoStmt::Phase { body, .. } => proto_has_stateful_loop_or_send(body),
        ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
            stmts_have_stateful_loop_or_send(body)
        }
        ProtoStmt::Stmt(s) => stmt_has_stateful_loop_or_send(s),
        ProtoStmt::State(_) => false,
    })
}

fn stmts_have_stateful_loop_or_send(stmts: &[Spanned<Stmt>]) -> bool {
    stmts.iter().any(|s| stmt_has_stateful_loop_or_send(&s.node))
}

fn stmt_has_stateful_loop_or_send(stmt: &Stmt) -> bool {
    match stmt {
        Stmt::While { .. } | Stmt::Loop { .. } | Stmt::Send { .. } | Stmt::Recv { .. } => true,
        Stmt::For { body, .. } => stmts_have_stateful_loop_or_send(body),
        Stmt::If { then_branch, else_branch, .. } => {
            stmts_have_stateful_loop_or_send(then_branch)
                || else_branch.as_deref().is_some_and(stmts_have_stateful_loop_or_send)
        }
        Stmt::Match { arms, .. } => arms.iter().any(|(_, b)| stmts_have_stateful_loop_or_send(b)),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// 6. W_MISSING_ZKP_VFY
// ---------------------------------------------------------------------------

fn sample_expr_is_proof_candidate(expr: &Expr) -> bool {
    match expr {
        Expr::Call { callee, args, .. } => {
            matches!(callee.node, Expr::Field { .. }) || args.len() >= 2
        }
        _ => false,
    }
}

fn pattern_is_tuple_like(pat: &Pattern) -> bool {
    matches!(pat, Pattern::Tuple(_) | Pattern::Constructor { .. })
}

fn collect_tuple_sample_vars_zkp(stmts: &[Spanned<ProtoStmt>], out: &mut BTreeSet<String>) {
    fn scan_stmt(stmt: &Stmt, out: &mut BTreeSet<String>) {
        match stmt {
            Stmt::Sample { pattern, dist } => {
                let take = pattern_is_tuple_like(pattern)
                    || sample_expr_is_proof_candidate(&dist.node);
                if take {
                    let mut names = Vec::new();
                    collect_pattern_idents(pattern, &mut names);
                    out.extend(names);
                }
            }
            Stmt::Assign { pattern, value, .. } => {
                if let Expr::InlineSample(inner) = &value.node {
                    let take = pattern_is_tuple_like(pattern)
                        || sample_expr_is_proof_candidate(&inner.node);
                    if take {
                        let mut names = Vec::new();
                        collect_pattern_idents(pattern, &mut names);
                        out.extend(names);
                    }
                }
            }
            Stmt::If { then_branch, else_branch, .. } => {
                for s in then_branch {
                    scan_stmt(&s.node, out);
                }
                if let Some(eb) = else_branch {
                    for s in eb {
                        scan_stmt(&s.node, out);
                    }
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                for s in body {
                    scan_stmt(&s.node, out);
                }
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    for s in body {
                        scan_stmt(&s.node, out);
                    }
                }
            }
            _ => {}
        }
    }
    for item in stmts {
        match &item.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_tuple_sample_vars_zkp(body, out),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                for s in body {
                    scan_stmt(&s.node, out);
                }
            }
            ProtoStmt::Stmt(s) => scan_stmt(s, out),
            _ => {}
        }
    }
}

fn collect_zkp_data_used_vars(stmts: &[Spanned<ProtoStmt>], out: &mut BTreeSet<String>) {
    fn scan_stmt(stmt: &Stmt, out: &mut BTreeSet<String>) {
        match stmt {
            Stmt::Assign { value, .. } => collect_expr_idents(&value.node, out),
            Stmt::Output(e) | Stmt::Yield(e) => collect_expr_idents(&e.node, out),
            Stmt::Deliver { msg, .. } => collect_expr_idents(&msg.node, out),
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => collect_expr_idents(&e.node, out),
            Stmt::If { then_branch, else_branch, .. } => {
                for s in then_branch {
                    scan_stmt(&s.node, out);
                }
                if let Some(eb) = else_branch {
                    for s in eb {
                        scan_stmt(&s.node, out);
                    }
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                for s in body {
                    scan_stmt(&s.node, out);
                }
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    for s in body {
                        scan_stmt(&s.node, out);
                    }
                }
            }
            _ => {}
        }
    }
    for item in stmts {
        match &item.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_zkp_data_used_vars(body, out),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                for s in body {
                    scan_stmt(&s.node, out);
                }
            }
            ProtoStmt::Stmt(s) => scan_stmt(s, out),
            _ => {}
        }
    }
}

fn collect_sent_proto_vars(stmts: &[Spanned<ProtoStmt>], out: &mut BTreeSet<String>) {
    for item in stmts {
        match &item.node {
            ProtoStmt::SendArrow { msg, .. } => collect_expr_idents(&msg.node, out),
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_sent_proto_vars(body, out),
            ProtoStmt::Stmt(s) => {
                if let Stmt::Send { msg, .. } = s {
                    collect_expr_idents(&msg.node, out);
                }
            }
            _ => {}
        }
    }
}

fn proto_has_any_verify(stmts: &[Spanned<ProtoStmt>]) -> bool {
    fn scan_stmt(stmt: &Stmt) -> bool {
        match stmt {
            Stmt::Verify { .. } | Stmt::Assert { .. } => true,
            Stmt::Expr(e) if expr_contains_verify_call(&e.node) => true,
            Stmt::If { then_branch, else_branch, .. } => {
                then_branch.iter().any(|s| scan_stmt(&s.node))
                    || else_branch
                        .as_ref()
                        .is_some_and(|eb| eb.iter().any(|s| scan_stmt(&s.node)))
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                body.iter().any(|s| scan_stmt(&s.node))
            }
            Stmt::Match { arms, .. } => arms
                .iter()
                .any(|(_, body)| body.iter().any(|s| scan_stmt(&s.node))),
            _ => false,
        }
    }
    for item in stmts {
        match &item.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                if proto_has_any_verify(body) {
                    return true;
                }
            }
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                if body.iter().any(|s| scan_stmt(&s.node)) {
                    return true;
                }
            }
            ProtoStmt::Stmt(s) => {
                if scan_stmt(s) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn collect_verify_referenced_vars(stmts: &[Spanned<ProtoStmt>], out: &mut BTreeSet<String>) {
    fn scan_stmt(stmt: &Stmt, out: &mut BTreeSet<String>) {
        match stmt {
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                if expr_contains_verify_call(&cond.node) {
                    collect_expr_idents(&cond.node, out);
                }
            }
            Stmt::Expr(e) if expr_contains_verify_call(&e.node) => {
                collect_expr_idents(&e.node, out);
            }
            Stmt::If { then_branch, else_branch, .. } => {
                for s in then_branch {
                    scan_stmt(&s.node, out);
                }
                if let Some(eb) = else_branch {
                    for s in eb {
                        scan_stmt(&s.node, out);
                    }
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                for s in body {
                    scan_stmt(&s.node, out);
                }
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    for s in body {
                        scan_stmt(&s.node, out);
                    }
                }
            }
            _ => {}
        }
    }
    for item in stmts {
        match &item.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_verify_referenced_vars(body, out),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                for s in body {
                    scan_stmt(&s.node, out);
                }
            }
            ProtoStmt::Stmt(s) => scan_stmt(s, out),
            _ => {}
        }
    }
}

fn collect_state_vars(stmts: &[Spanned<ProtoStmt>], out: &mut BTreeSet<String>) {
    for item in stmts {
        match &item.node {
            ProtoStmt::State(fields) => {
                for (name, _) in fields {
                    out.insert(name.clone());
                }
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_state_vars(body, out),
            _ => {}
        }
    }
}

fn check_missing_zkp_verify(
    proto_name: &str,
    body: &[Spanned<ProtoStmt>],
    proto_span: Span,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut state_vars = BTreeSet::new();
    collect_state_vars(body, &mut state_vars);

    let mut tuple_vars = BTreeSet::new();
    collect_tuple_sample_vars_zkp(body, &mut tuple_vars);
    let mut data_used = BTreeSet::new();
    collect_zkp_data_used_vars(body, &mut data_used);
    let mut proof_like: BTreeSet<String> = tuple_vars
        .iter()
        .filter(|v| !data_used.contains(*v))
        .cloned()
        .collect();
    if proof_like.is_empty() {
        let mut sent = BTreeSet::new();
        collect_sent_proto_vars(body, &mut sent);
        let mut verify_refs = BTreeSet::new();
        collect_verify_referenced_vars(body, &mut verify_refs);
        let sent_filtered: BTreeSet<String> = sent
            .into_iter()
            .filter(|v| !data_used.contains(v))
            .collect();
        if !verify_refs.is_empty() {
            proof_like.extend(sent_filtered.intersection(&verify_refs).cloned());
        } else if !proto_has_any_verify(body) {
            proof_like.extend(sent_filtered);
        }
    }
    if proof_like.is_empty() {
        return;
    }

    let mut received_proofs: Vec<(String, Span)> = Vec::new();
    let mut verified_any = false;
    let mut verified_vars: BTreeSet<String> = BTreeSet::new();
    let mut state_updated_before_verify: Option<(String, Span)> = None;
    let mut any_state_updated = false;

    walk_zkp_proto(
        body,
        &state_vars,
        &proof_like,
        &mut received_proofs,
        &mut verified_any,
        &mut verified_vars,
        &mut state_updated_before_verify,
        &mut any_state_updated,
    );

    if received_proofs.is_empty() {
        return;
    }

    let unverified: Vec<(String, Span)> = received_proofs
        .into_iter()
        .filter(|(v, _)| !verified_vars.contains(v))
        .collect();

    if any_state_updated && (!unverified.is_empty() || !verified_any) {
        let (pvar, span) = unverified
            .first()
            .cloned()
            .unwrap_or((String::from("proof"), proto_span));
        diags.push(
            DiagnosticEnvelope::warning(
                "W_MISSING_ZKP_VFY",
                span,
                format!(
                    "protocol '{proto_name}' receives proof-like '{pvar}' and updates state without a dominating cryptographic verify statement"
                ),
            )
            .with_repair(format!("Add 'verify ZKP.verify(..., {pvar}) else abort(\"bad_zkp\")' before updating state.")),
        );
    } else if let Some((svar, span)) = state_updated_before_verify {
        diags.push(
            DiagnosticEnvelope::warning(
                "W_MISSING_ZKP_VFY",
                span,
                format!(
                    "protocol '{proto_name}' updates state '{svar}' before verifying the received proof-like object"
                ),
            )
            .with_repair("Move the verify check before any state mutation."),
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn walk_zkp_proto(
    stmts: &[Spanned<ProtoStmt>],
    state_vars: &BTreeSet<String>,
    proof_like: &BTreeSet<String>,
    received_proofs: &mut Vec<(String, Span)>,
    verified_any: &mut bool,
    verified_vars: &mut BTreeSet<String>,
    state_updated_before_verify: &mut Option<(String, Span)>,
    any_state_updated: &mut bool,
) {
    for item in stmts {
        match &item.node {
            ProtoStmt::SendArrow { msg, .. } => {
                let mut idents = BTreeSet::new();
                collect_expr_idents(&msg.node, &mut idents);
                for v in idents {
                    if proof_like.contains(&v)
                        && !received_proofs.iter().any(|(existing, _)| existing == &v)
                    {
                        received_proofs.push((v, msg.span));
                    }
                }
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                walk_zkp_proto(
                    body,
                    state_vars,
                    proof_like,
                    received_proofs,
                    verified_any,
                    verified_vars,
                    state_updated_before_verify,
                    any_state_updated,
                );
            }
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                walk_zkp_stmts(
                    body,
                    state_vars,
                    proof_like,
                    received_proofs,
                    verified_any,
                    verified_vars,
                    state_updated_before_verify,
                    any_state_updated,
                );
            }
            ProtoStmt::Stmt(s) => {
                walk_zkp_stmt(
                    s,
                    item.span,
                    state_vars,
                    proof_like,
                    received_proofs,
                    verified_any,
                    verified_vars,
                    state_updated_before_verify,
                    any_state_updated,
                );
            }
            ProtoStmt::State(_) => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn walk_zkp_stmts(
    stmts: &[Spanned<Stmt>],
    state_vars: &BTreeSet<String>,
    proof_like: &BTreeSet<String>,
    received_proofs: &mut Vec<(String, Span)>,
    verified_any: &mut bool,
    verified_vars: &mut BTreeSet<String>,
    state_updated_before_verify: &mut Option<(String, Span)>,
    any_state_updated: &mut bool,
) {
    for s in stmts {
        walk_zkp_stmt(
            &s.node,
            s.span,
            state_vars,
            proof_like,
            received_proofs,
            verified_any,
            verified_vars,
            state_updated_before_verify,
            any_state_updated,
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn walk_zkp_stmt(
    stmt: &Stmt,
    span: Span,
    state_vars: &BTreeSet<String>,
    proof_like: &BTreeSet<String>,
    received_proofs: &mut Vec<(String, Span)>,
    verified_any: &mut bool,
    verified_vars: &mut BTreeSet<String>,
    state_updated_before_verify: &mut Option<(String, Span)>,
    any_state_updated: &mut bool,
) {
    match stmt {
        Stmt::Recv { pattern, .. } => {
            let mut names = Vec::new();
            collect_pattern_idents(pattern, &mut names);
            for n in names {
                if proof_like.contains(&n)
                    && !received_proofs.iter().any(|(e, _)| e == &n)
                {
                    received_proofs.push((n, span));
                }
            }
        }
        Stmt::Verify { cond, .. } => {
            // Only a cryptographic verification unlocks a pending proof-like value;
            // a length/non-cryptographic verify does not clear it.
            if expr_contains_verify_call(&cond.node) {
                *verified_any = true;
                let mut refs = BTreeSet::new();
                collect_expr_idents(&cond.node, &mut refs);
                for r in refs {
                    if proof_like.contains(&r) {
                        verified_vars.insert(r);
                    }
                }
            }
        }
        Stmt::Expr(e) if expr_contains_verify_call(&e.node) => {
            *verified_any = true;
            let mut refs = BTreeSet::new();
            collect_expr_idents(&e.node, &mut refs);
            for r in refs {
                if proof_like.contains(&r) {
                    verified_vars.insert(r);
                }
            }
        }
        Stmt::Assign { pattern, .. } => {
            if !received_proofs.is_empty() {
                let mut target_name = None;
                let mut is_state_mutation = false;
                match pattern {
                    Pattern::Ident(n) if state_vars.contains(n) => {
                        is_state_mutation = true;
                        target_name = Some(n.clone());
                    }
                    Pattern::Field { base, .. } | Pattern::Index { base, .. } => {
                        if state_vars.is_empty() || state_vars.contains(base) {
                            is_state_mutation = true;
                            target_name = Some(base.clone());
                        }
                    }
                    _ => {}
                }
                if is_state_mutation {
                    *any_state_updated = true;
                    let unverified_pending = received_proofs
                        .iter()
                        .any(|(p, _)| !verified_vars.contains(p));
                    if unverified_pending && state_updated_before_verify.is_none() {
                        *state_updated_before_verify = Some((
                            target_name.unwrap_or_else(|| "state".to_string()),
                            span,
                        ));
                    }
                }
            }
        }
        Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
            walk_zkp_stmts(
                body,
                state_vars,
                proof_like,
                received_proofs,
                verified_any,
                verified_vars,
                state_updated_before_verify,
                any_state_updated,
            );
        }
        Stmt::If { then_branch, else_branch, .. } => {
            walk_zkp_stmts(
                then_branch,
                state_vars,
                proof_like,
                received_proofs,
                verified_any,
                verified_vars,
                state_updated_before_verify,
                any_state_updated,
            );
            if let Some(eb) = else_branch {
                walk_zkp_stmts(
                    eb,
                    state_vars,
                    proof_like,
                    received_proofs,
                    verified_any,
                    verified_vars,
                    state_updated_before_verify,
                    any_state_updated,
                );
            }
        }
        Stmt::Match { arms, .. } => {
            for (_, body) in arms {
                walk_zkp_stmts(
                    body,
                    state_vars,
                    proof_like,
                    received_proofs,
                    verified_any,
                    verified_vars,
                    state_updated_before_verify,
                    any_state_updated,
                );
            }
        }
        _ => {}
    }
}

// 8. E_COHORT_THRESHOLD_EXCEEDS_SIZE / W_COHORT_ZERO_THRESHOLD
// ---------------------------------------------------------------------------

fn check_cohort_declarations(
    decls: &[&Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for decl in decls {
        let (owner_kind, owner_name, cohorts) = match &decl.node {
            TopDecl::Protocol { name, cohorts, .. } => {
                ("protocol", name.as_str(), cohorts.as_slice())
            }
            TopDecl::Functionality { name, cohorts, .. } => {
                ("functionality", name.as_str(), cohorts.as_slice())
            }
            _ => continue,
        };

        for cohort in lower_cohort_decls(cohorts) {
            if let (Some(size), Some(threshold)) = (cohort.size_const, cohort.threshold_const) {
                if threshold >= size {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_COHORT_THRESHOLD_EXCEEDS_SIZE",
                            OvenVerdict::Underbaked,
                            cohort.span,
                            format!(
                                "cohort '{}' in {owner_kind} '{owner_name}' has threshold {threshold} >= size {size}",
                                cohort.name
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(format!(
                            "Set threshold strictly smaller than cohort size (e.g., 0 < threshold < {size})."
                        )),
                    );
                } else if threshold == 0 {
                    diags.push(
                        DiagnosticEnvelope::warning(
                            "W_COHORT_ZERO_THRESHOLD",
                            cohort.span,
                            format!(
                                "cohort '{}' in {owner_kind} '{owner_name}' declares threshold 0",
                                cohort.name
                            ),
                        )
                        .with_repair(
                            "Specify a positive corruption threshold (1 <= threshold < size) or omit 'threshold:'.",
                        ),
                    );
                }
            } else if cohort.threshold_const == Some(0) {
                diags.push(
                    DiagnosticEnvelope::warning(
                        "W_COHORT_ZERO_THRESHOLD",
                        cohort.span,
                        format!(
                            "cohort '{}' in {owner_kind} '{owner_name}' declares threshold 0",
                            cohort.name
                        ),
                    )
                    .with_repair(
                        "Specify a positive corruption threshold or omit 'threshold:'.",
                    ),
                );
            }
        }
    }
}

// ---------------------------------------------------------------------------
// 9. Abadi-Needham Principles 1-6 Static Protocol Lints & W_CBCMAC_VARLEN
//    (W_AN_ENC_WITHOUT_MAC, W_AN_MISSING_IDENTITY, W_AN_MISSING_FRESHNESS,
//     W_CBCMAC_VARLEN)
// ---------------------------------------------------------------------------

fn check_abadi_needham_and_cbcmac(ir: &TypedIr, diags: &mut Vec<DiagnosticEnvelope>) {
    let file_allowed = file_allows_abadi_needham(&ir.ast.source);
    let schemes = build_scheme_kind_table(ir);
    walk_an_top_decls(&ir.ast.items, file_allowed, &schemes, diags);
}

/// Metadata for a user-declared `scheme`, keyed by its qualified name.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct SchemeKindMeta {
    kind: SchemeKind,
    is_aead: bool,
}

type SchemeKindTable = BTreeMap<String, SchemeKindMeta>;

fn build_scheme_kind_table(ir: &TypedIr) -> SchemeKindTable {
    let mut table = BTreeMap::new();
    for scheme in &ir.schemes {
        if let Some(kind) = scheme.effective_kind {
            table.insert(
                scheme.qualified_name.clone(),
                SchemeKindMeta {
                    kind,
                    is_aead: scheme.is_aead,
                },
            );
        }
    }
    table
}

/// Extract `(owner_path, method)` from a callee expression like `AES_CTR.encrypt`,
/// `std.sym.AES_CTR.encrypt`, `M.S.encrypt`, or `Enc`.
fn split_callee_owner_path(callee: &Expr) -> Option<(Option<String>, String)> {
    match callee {
        Expr::Ident(name) => Some((None, name.clone())),
        Expr::Field { base, field } => {
            let mut segs = Vec::new();
            let mut cur = &base.node;
            loop {
                match cur {
                    Expr::Ident(name) => {
                        segs.push(name.clone());
                        break;
                    }
                    Expr::Field { base: b, field: f } => {
                        segs.push(f.clone());
                        cur = &b.node;
                    }
                    _ => return None,
                }
            }
            segs.reverse();
            Some((Some(segs.join(".")), field.clone()))
        }
        _ => None,
    }
}

fn lookup_scheme_meta<'a>(
    table: &'a SchemeKindTable,
    owner: &str,
) -> Option<SchemeKindMeta> {
    if let Some(meta) = table.get(owner) {
        return Some(*meta);
    }
    // Support calls from inside a module that omit the module prefix, e.g.
    // `W.encrypt` resolving to `Crypto.W.encrypt`, but only when unambiguous.
    let suffix = format!(".{owner}");
    let mut matches = table
        .iter()
        .filter(|(qualified, _)| qualified.ends_with(&suffix));
    let (_, first) = matches.next()?;
    if matches.next().is_some() {
        return None;
    }
    Some(*first)
}

fn scheme_call_meta(
    callee: &Expr,
    table: &SchemeKindTable,
) -> Option<(SchemeKindMeta, String)> {
    let (owner, method) = split_callee_owner_path(callee)?;
    let owner = owner?;
    let meta = lookup_scheme_meta(table, &owner)?;
    Some((meta, method))
}

fn has_allow_abadi_needham_attr(attrs: &[Attr]) -> bool {
    attrs.iter().any(attr_allows_abadi_needham)
}

fn attr_allows_abadi_needham(attr: &Attr) -> bool {
    attr.name == "allow" && attr.args.iter().any(|a| is_an_allow_arg(&a.value.node))
}

fn is_an_allow_arg(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(s) | Expr::Str(s) => matches!(
            s.as_str(),
            "abadi_needham"
                | "W_AN_ENC_WITHOUT_MAC"
                | "W_AN_MISSING_IDENTITY"
                | "W_AN_MISSING_FRESHNESS"
                | "W_CBCMAC_VARLEN"
                | "cbcmac_varlen"
        ),
        _ => false,
    }
}

fn file_allows_abadi_needham(source: &str) -> bool {
    let lines: Vec<&str> = source.lines().collect();
    for (idx, raw) in lines.iter().enumerate() {
        let trimmed = raw.trim();
        if trimmed.is_empty() || trimmed.starts_with("//") {
            continue;
        }
        if trimmed.contains("#![allow(abadi_needham") {
            return true;
        }
        let is_allow_line = trimmed == "@allow(abadi_needham)"
            || trimmed == "[allow(abadi_needham)]";
        if is_allow_line {
            for next_raw in &lines[idx + 1..] {
                let next = next_raw.trim();
                if next.is_empty() || next.starts_with("//") {
                    continue;
                }
                if next.starts_with("level ")
                    || next.starts_with("import ")
                    || next.starts_with("@allow(")
                    || next.starts_with("[allow(")
                {
                    return true;
                }
                break;
            }
        }
    }
    false
}

fn walk_an_top_decls(
    decls: &[Spanned<TopDecl>],
    inherited_allow: bool,
    schemes: &SchemeKindTable,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for item in decls {
        match &item.node {
            TopDecl::Module { attrs, body, .. }
            | TopDecl::Algebra { attrs, body, .. }
            | TopDecl::Scheme { attrs, body, .. } => {
                let allow = inherited_allow || has_allow_abadi_needham_attr(attrs);
                walk_an_top_decls(body, allow, schemes, diags);
            }
            TopDecl::Impl { .. } => {}
            TopDecl::Protocol { attrs, name, params, body, .. } => {
                let allow = inherited_allow || has_allow_abadi_needham_attr(attrs);
                if !allow {
                    lint_protocol_abadi_needham(name, body, schemes, diags);
                    check_cbcmac_in_proto(name, params, body, diags);
                }
            }
            TopDecl::Functionality { attrs, name, params, body, .. } => {
                let allow = inherited_allow || has_allow_abadi_needham_attr(attrs);
                if !allow {
                    check_cbcmac_in_proto(name, params, body, diags);
                }
            }
            TopDecl::Fn { attrs, name, params, body, .. } => {
                let allow = inherited_allow || has_allow_abadi_needham_attr(attrs);
                if !allow {
                    check_cbcmac_in_fn(name, params, body, diags);
                }
            }
            TopDecl::Game { attrs, name, body, .. } => {
                let allow = inherited_allow || has_allow_abadi_needham_attr(attrs);
                if !allow {
                    check_cbcmac_in_fn(name, &[], body, diags);
                }
            }
            TopDecl::Assumption { attrs, games, .. } => {
                let allow = inherited_allow || has_allow_abadi_needham_attr(attrs);
                walk_an_top_decls(games, allow, schemes, diags);
            }
            TopDecl::Reduction { attrs, name, params, body, .. } => {
                let allow = inherited_allow || has_allow_abadi_needham_attr(attrs);
                if !allow {
                    check_cbcmac_in_fn(name, params, body, diags);
                }
            }
            TopDecl::Stmt(s) => {
                if !inherited_allow {
                    let mut calls = Vec::new();
                    collect_cbcmac_calls_stmt(s, item.span, &mut calls);
                    if !calls.is_empty() && !stmt_has_fixed_len_check(s) {
                        for span in calls {
                            emit_cbcmac_varlen("top-level script", span, diags);
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

/// Extract `(owner, method)` from a callee expression like `AES_CTR.encrypt`,
/// `std.sym.AES_CTR.encrypt`, or `Enc`.
fn split_callee_owner_method(callee: &Expr) -> (Option<&str>, &str) {
    match callee {
        Expr::Ident(name) => (None, name.as_str()),
        Expr::Field { base, field } => {
            let owner = match &base.node {
                Expr::Ident(o) => Some(o.as_str()),
                Expr::Field { field: o, .. } => Some(o.as_str()),
                _ => None,
            };
            (owner, field.as_str())
        }
        _ => (None, ""),
    }
}

fn is_unauthenticated_sym_enc(callee: &Expr, schemes: &SchemeKindTable) -> bool {
    if let Some((meta, method)) = scheme_call_meta(callee, schemes) {
        let role = canonical_method_role(&method);
        return matches!(
            (meta.kind, meta.is_aead, role),
            (SchemeKind::SymEnc | SchemeKind::BlockCipher, false, Some("encrypt"))
        );
    }
    let (owner, method) = split_callee_owner_method(callee);
    if matches!(method, "encrypt" | "enc" | "encrypt_block" | "seal") {
        if let Some(owner) = owner {
            if let Some(info) = lookup_primitive_or_alias(owner) {
                return matches!(
                    info.kind,
                    PrimitiveKind::SymEncMode
                        | PrimitiveKind::BlockCipher
                        | PrimitiveKind::StreamCipher
                        | PrimitiveKind::ClassicalCipher
                );
            }
            // Bare `Enc` / `SymEnc` language-level encryption constructor.
            if matches!(owner, "Enc" | "Encrypt" | "SymEnc") {
                return true;
            }
        }
    }
    matches!(method, "AES_CBC" | "AES_CBC_NoMAC" | "AES_CTR" | "AES_CFB" | "AES_OFB")
        || matches!(owner, Some("Enc" | "Encrypt" | "SymEnc"))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AuthCallKind {
    Encrypt,
    Sign,
}

fn classify_auth_enc_or_sign_call(
    callee: &Expr,
    schemes: &SchemeKindTable,
) -> Option<AuthCallKind> {
    if let Some((meta, method)) = scheme_call_meta(callee, schemes) {
        match (meta.kind, canonical_method_role(&method)) {
            (SchemeKind::SymEnc | SchemeKind::PKE, Some("encrypt")) => {
                return Some(AuthCallKind::Encrypt);
            }
            (SchemeKind::Sig, Some("sign")) => return Some(AuthCallKind::Sign),
            _ => {}
        }
    }
    let (owner, method) = split_callee_owner_method(callee);
    if matches!(method, "encrypt" | "enc" | "seal") {
        if let Some(owner) = owner {
            if let Some(info) = lookup_primitive_or_alias(owner) {
                if matches!(
                    info.kind,
                    PrimitiveKind::Aead
                        | PrimitiveKind::SymEncMode
                        | PrimitiveKind::BlockCipher
                        | PrimitiveKind::StreamCipher
                        | PrimitiveKind::Pke
                ) {
                    return Some(AuthCallKind::Encrypt);
                }
            } else if matches!(owner, "AEAD" | "PKE" | "SymEnc" | "Enc") {
                return Some(AuthCallKind::Encrypt);
            }
        }
    }
    if method == "sign" {
        if let Some(owner) = owner {
            if let Some(info) = lookup_primitive_or_alias(owner) {
                if matches!(
                    info.kind,
                    PrimitiveKind::Signature
                        | PrimitiveKind::ThresholdSig
                        | PrimitiveKind::AdaptorSig
                ) {
                    return Some(AuthCallKind::Sign);
                }
            } else if matches!(owner, "Sig" | "DS" | "Sign") {
                return Some(AuthCallKind::Sign);
            }
        }
    }
    match (owner, method) {
        (None, "Enc" | "Encrypt" | "SymEnc" | "AEAD_Enc") => Some(AuthCallKind::Encrypt),
        (None, "Sign" | "Sig") => Some(AuthCallKind::Sign),
        _ => None,
    }
}

fn is_integrity_call(callee: &Expr, schemes: &SchemeKindTable) -> bool {
    if is_integrity_scheme_call(callee, schemes) {
        return true;
    }
    let (owner, method) = split_callee_owner_method(callee);
    if let Some(owner) = owner {
        if let Some(info) = lookup_primitive_or_alias(owner) {
            return matches!(
                info.kind,
                PrimitiveKind::Aead
                    | PrimitiveKind::Mac
                    | PrimitiveKind::Signature
                    | PrimitiveKind::ThresholdSig
                    | PrimitiveKind::AdaptorSig
                    | PrimitiveKind::Kdf
                    | PrimitiveKind::Zkp
            ) || matches!(
                method,
                "verify" | "verify_block" | "mac" | "tag" | "sign" | "keyed_hash"
            );
        }
    }
    // Bare primitive function calls such as `HMAC_SHA256(k, m)` or `AES_CMAC(k, m)`.
    if let Expr::Ident(name) = callee {
        if let Some(info) = lookup_primitive_or_alias(name) {
            return matches!(
                info.kind,
                PrimitiveKind::Mac
                    | PrimitiveKind::Signature
                    | PrimitiveKind::Kdf
                    | PrimitiveKind::Aead
            );
        }
    }
    false
}

fn is_integrity_scheme_call(callee: &Expr, schemes: &SchemeKindTable) -> bool {
    let Some((meta, _method)) = scheme_call_meta(callee, schemes) else {
        return false;
    };
    meta.is_aead
        || matches!(
            meta.kind,
            SchemeKind::MAC | SchemeKind::Sig
        )
}

fn expr_contains_integrity_call(expr: &Expr, schemes: &SchemeKindTable) -> bool {
    match expr {
        Expr::Call { callee, using, args } => {
            is_integrity_call(&callee.node, schemes)
                || expr_contains_integrity_call(&callee.node, schemes)
                || using
                    .iter()
                    .any(|(_, e)| expr_contains_integrity_call(&e.node, schemes))
                || args
                    .iter()
                    .any(|a| expr_contains_integrity_call(&a.value.node, schemes))
        }
        Expr::Ident(_) | Expr::Int(_) | Expr::BigInt(_) | Expr::Float(_)
        | Expr::Bool(_) | Expr::Str(_) | Expr::Bits { .. } | Expr::HexBytes(_) => false,
        Expr::Field { base, .. } => expr_contains_integrity_call(&base.node, schemes),
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => expr_contains_integrity_call(&expr.node, schemes),
        Expr::Binary { lhs, rhs, .. } => {
            expr_contains_integrity_call(&lhs.node, schemes)
                || expr_contains_integrity_call(&rhs.node, schemes)
        }
        Expr::Index { base, index } => {
            expr_contains_integrity_call(&base.node, schemes)
                || expr_contains_integrity_call(&index.node, schemes)
        }
        Expr::Slice { base, start, end } => {
            expr_contains_integrity_call(&base.node, schemes)
                || start
                    .as_ref()
                    .is_some_and(|s| expr_contains_integrity_call(&s.node, schemes))
                || end
                    .as_ref()
                    .is_some_and(|e| expr_contains_integrity_call(&e.node, schemes))
        }
        Expr::Range { start, end, .. } => {
            expr_contains_integrity_call(&start.node, schemes)
                || expr_contains_integrity_call(&end.node, schemes)
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            xs.iter().any(|e| expr_contains_integrity_call(&e.node, schemes))
        }
        Expr::Map(xs) => xs
            .iter()
            .any(|(k, v)| {
                expr_contains_integrity_call(&k.node, schemes)
                    || expr_contains_integrity_call(&v.node, schemes)
            }),
        Expr::ListComp { elem, iter, filter, .. }
        | Expr::SetComp { elem, iter, filter, .. } => {
            expr_contains_integrity_call(&elem.node, schemes)
                || expr_contains_integrity_call(&iter.node, schemes)
                || filter
                    .as_ref()
                    .is_some_and(|f| expr_contains_integrity_call(&f.node, schemes))
        }
        Expr::Lambda { body: LambdaBody::Expr(e), .. } => {
            expr_contains_integrity_call(&e.node, schemes)
        }
        Expr::Lambda { body: LambdaBody::Block(stmts), .. } => stmts.iter().any(|s| match &s.node {
            Stmt::Assign { value, .. } => expr_contains_integrity_call(&value.node, schemes),
            Stmt::Expr(e) | Stmt::Output(e) | Stmt::Yield(e) => {
                expr_contains_integrity_call(&e.node, schemes)
            }
            Stmt::Return(Some(e)) => expr_contains_integrity_call(&e.node, schemes),
            _ => false,
        }),
        Expr::IfExpr { cond, then_expr, else_expr } => {
            expr_contains_integrity_call(&cond.node, schemes)
                || expr_contains_integrity_call(&then_expr.node, schemes)
                || expr_contains_integrity_call(&else_expr.node, schemes)
        }
        _ => false,
    }
}

fn is_session_key_ident(name: &str) -> bool {
    let low = name.to_lowercase();
    matches!(
        low.as_str(),
        "k_ab"
            | "k_ba"
            | "session_key"
            | "sk_sess"
            | "sess_key"
            | "k_sess"
            | "k_session"
            | "shared_key"
            | "key_ab"
            | "k_share"
    ) || low.starts_with("session_key")
        || low.starts_with("sk_sess")
        || low.starts_with("k_sess")
        || low.ends_with("_session_key")
        || low.ends_with("_sess_key")
}

fn is_auth_nonce_ident(name: &str) -> bool {
    let low = name.to_lowercase();
    matches!(
        low.as_str(),
        "nonce" | "n_a" | "n_b" | "na" | "nb" | "n_s" | "n_c" | "chal" | "challenge" | "fresh"
    ) || low.starts_with("nonce_")
        || low.starts_with("chal_")
        || low.ends_with("_nonce")
}

fn is_timestamp_ident(name: &str) -> bool {
    let low = name.to_lowercase();
    matches!(
        low.as_str(),
        "ts" | "timestamp" | "epoch" | "time" | "t_now" | "t_exp" | "expiry" | "seq" | "seq_no"
    ) || low.starts_with("ts_")
        || low.starts_with("timestamp_")
        || low.starts_with("epoch_")
        || low.ends_with("_ts")
        || low.ends_with("_timestamp")
        || low.ends_with("_epoch")
}

fn is_freshness_ident(name: &str, sampled_vars: &BTreeSet<String>) -> bool {
    if is_session_key_ident(name) {
        return false;
    }
    if is_timestamp_ident(name) || is_auth_nonce_ident(name) {
        return true;
    }
    if sampled_vars.contains(name) {
        let low = name.to_lowercase();
        let looks_like_key = low == "k"
            || low == "sk"
            || low.starts_with("k_")
            || low.starts_with("sk_")
            || low.ends_with("_key");
        return !looks_like_key;
    }
    false
}

fn is_party_identity_ident(name: &str, parties: &BTreeSet<String>) -> bool {
    if parties.contains(name) {
        return true;
    }
    let low = name.to_lowercase();
    matches!(
        low.as_str(),
        "alice"
            | "bob"
            | "charlie"
            | "server"
            | "client"
            | "initiator"
            | "responder"
            | "sender"
            | "receiver"
            | "verifier"
            | "prover"
            | "kdc"
            | "ca"
            | "ttp"
            | "id"
            | "identity"
            | "party"
            | "peer"
            | "pid"
            | "sid"
    ) || low.starts_with("id_")
        || low.starts_with("pk_")
        || low.starts_with("vk_")
        || low.starts_with("cert_")
        || low.starts_with("party_")
        || low.starts_with("peer_")
        || low.ends_with("_id")
        || low.ends_with("_pk")
        || low.ends_with("_vk")
        || low.ends_with("_cert")
}

#[derive(Default)]
struct AnProtoFacts {
    parties: BTreeSet<String>,
    round_count: usize,
    has_loop_round: bool,
    send_count: usize,
    sampled_vars: BTreeSet<String>,
    var_defs: BTreeMap<String, Vec<Spanned<Expr>>>,
    sent_exprs: Vec<Spanned<Expr>>,
    has_integrity_protection: bool,
    /// Identifier sets of arguments passed to resolved integrity calls (AEAD/MAC/Sig/KDF/ZKP).
    integrity_calls: Vec<BTreeSet<String>>,
    /// Variables assigned from an expression that directly contains an integrity call.
    integrity_assigned_vars: BTreeSet<String>,
    schemes: SchemeKindTable,
}

impl AnProtoFacts {
    fn is_multi_round(&self) -> bool {
        self.round_count >= 2 || self.has_loop_round || self.send_count >= 2
    }

    fn collect_proto(&mut self, stmts: &[Spanned<ProtoStmt>]) {
        for item in stmts {
            match &item.node {
                ProtoStmt::State(fields) => {
                    for (name, e) in fields {
                        self.var_defs.entry(name.clone()).or_default().push(e.clone());
                        if expr_contains_integrity_call(&e.node, &self.schemes) {
                            self.integrity_assigned_vars.insert(name.clone());
                        }
                        self.scan_expr_for_integrity(&e.node);
                    }
                }
                ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                    self.round_count += 1;
                    self.collect_proto(body);
                }
                ProtoStmt::LoopRound { body, .. } => {
                    self.has_loop_round = true;
                    self.collect_proto(body);
                }
                ProtoStmt::PartyBlock { party, body } => {
                    self.parties.insert(party.clone());
                    self.collect_stmts(body);
                }
                ProtoStmt::OnHandler { body, .. } => {
                    self.collect_stmts(body);
                }
                ProtoStmt::SendArrow { from, to, msg } => {
                    self.parties.insert(from.clone());
                    self.parties.insert(to.clone());
                    self.send_count += 1;
                    self.sent_exprs.push(msg.clone());
                    self.scan_expr_for_integrity(&msg.node);
                }
                ProtoStmt::Stmt(s) => self.collect_stmt(s),
            }
        }
    }

    fn collect_stmts(&mut self, stmts: &[Spanned<Stmt>]) {
        for s in stmts {
            self.collect_stmt(&s.node);
        }
    }

    fn collect_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Assign { pattern, value, .. } => {
                if let Pattern::Ident(name) = pattern {
                    if matches!(&value.node, Expr::InlineSample(_)) {
                        self.sampled_vars.insert(name.clone());
                    }
                    self.var_defs.entry(name.clone()).or_default().push(value.clone());
                }
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                if expr_contains_integrity_call(&value.node, &self.schemes) {
                    for name in bound {
                        self.integrity_assigned_vars.insert(name);
                    }
                }
                self.scan_expr_for_integrity(&value.node);
            }
            Stmt::Sample { pattern, dist } => {
                let mut names = Vec::new();
                collect_pattern_idents(pattern, &mut names);
                for n in names {
                    self.sampled_vars.insert(n);
                }
                self.scan_expr_for_integrity(&dist.node);
            }
            Stmt::Send { to: party, msg } | Stmt::Deliver { party, msg } => {
                self.parties.insert(party.clone());
                self.send_count += 1;
                self.sent_exprs.push(msg.clone());
                self.scan_expr_for_integrity(&msg.node);
            }
            Stmt::Verify { cond, .. } => {
                if expr_contains_verify_call(&cond.node)
                    && expr_contains_integrity_call(&cond.node, &self.schemes)
                {
                    self.has_integrity_protection = true;
                }
                self.scan_expr_for_integrity(&cond.node);
            }
            Stmt::Assert { cond, .. } => self.scan_expr_for_integrity(&cond.node),
            Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
                self.scan_expr_for_integrity(&e.node);
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                self.scan_expr_for_integrity(&e.node);
            }
            Stmt::For { iter, body, .. } => {
                self.scan_expr_for_integrity(&iter.node);
                self.collect_stmts(body);
            }
            Stmt::While { cond, body, .. } => {
                self.scan_expr_for_integrity(&cond.node);
                self.collect_stmts(body);
            }
            Stmt::Loop { body } => self.collect_stmts(body),
            Stmt::If { cond, then_branch, else_branch } => {
                self.scan_expr_for_integrity(&cond.node);
                self.collect_stmts(then_branch);
                if let Some(eb) = else_branch {
                    self.collect_stmts(eb);
                }
            }
            Stmt::Match { scrutinee, arms } => {
                self.scan_expr_for_integrity(&scrutinee.node);
                for (_, body) in arms {
                    self.collect_stmts(body);
                }
            }
            _ => {}
        }
    }

    fn finish_integrity(&mut self, schemes: &SchemeKindTable) {
        // Compute the set of variables whose values can reach a sent message.
        let mut sent_vars = BTreeSet::new();
        for e in &self.sent_exprs {
            collect_expr_idents(&e.node, &mut sent_vars);
        }
        let mut changed = true;
        while changed {
            changed = false;
            let snapshot: Vec<String> = sent_vars.iter().cloned().collect();
            for v in snapshot {
                if let Some(defs) = self.var_defs.get(&v) {
                    for def in defs {
                        let mut ids = BTreeSet::new();
                        collect_expr_idents(&def.node, &mut ids);
                        for id in ids {
                            if sent_vars.insert(id) {
                                changed = true;
                            }
                        }
                    }
                }
            }
        }
        let sent_directly_protected = self
            .sent_exprs
            .iter()
            .any(|e| expr_contains_integrity_call(&e.node, schemes));
        let assigned_protected = self
            .integrity_assigned_vars
            .iter()
            .any(|v| sent_vars.contains(v));
        let companion_protected = self.integrity_calls.iter().any(|arg_ids| {
            arg_ids
                .iter()
                .any(|id| sent_vars.contains(id) || self.integrity_assigned_vars.contains(id))
        });
        self.has_integrity_protection =
            sent_directly_protected || assigned_protected || companion_protected;
    }

    fn scan_expr_for_integrity(&mut self, expr: &Expr) {
        match expr {
            // Bare identifiers/fields are NOT integrity protection; only resolved calls are.
            Expr::Ident(_) => {}
            Expr::Field { base, .. } => {
                self.scan_expr_for_integrity(&base.node);
            }
            Expr::Call { callee, using, args } => {
                if is_integrity_call(&callee.node, &self.schemes) {
                    let mut arg_ids = BTreeSet::new();
                    collect_expr_idents(&callee.node, &mut arg_ids);
                    for (_, e) in using {
                        collect_expr_idents(&e.node, &mut arg_ids);
                    }
                    for a in args {
                        collect_expr_idents(&a.value.node, &mut arg_ids);
                    }
                    self.integrity_calls.push(arg_ids);
                }
                self.scan_expr_for_integrity(&callee.node);
                for (_, e) in using {
                    self.scan_expr_for_integrity(&e.node);
                }
                for a in args {
                    self.scan_expr_for_integrity(&a.value.node);
                }
            }
            Expr::Unary { expr, .. }
            | Expr::InlineSample(expr)
            | Expr::Card(expr)
            | Expr::Prob(expr) => self.scan_expr_for_integrity(&expr.node),
            Expr::Binary { lhs, rhs, .. } => {
                self.scan_expr_for_integrity(&lhs.node);
                self.scan_expr_for_integrity(&rhs.node);
            }
            Expr::Index { base, index } => {
                self.scan_expr_for_integrity(&base.node);
                self.scan_expr_for_integrity(&index.node);
            }
            Expr::Slice { base, start, end } => {
                self.scan_expr_for_integrity(&base.node);
                if let Some(s) = start {
                    self.scan_expr_for_integrity(&s.node);
                }
                if let Some(e) = end {
                    self.scan_expr_for_integrity(&e.node);
                }
            }
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
                for x in xs {
                    self.scan_expr_for_integrity(&x.node);
                }
            }
            Expr::Map(xs) => {
                for (k, v) in xs {
                    self.scan_expr_for_integrity(&k.node);
                    self.scan_expr_for_integrity(&v.node);
                }
            }
            Expr::IfExpr { cond, then_expr, else_expr } => {
                self.scan_expr_for_integrity(&cond.node);
                self.scan_expr_for_integrity(&then_expr.node);
                self.scan_expr_for_integrity(&else_expr.node);
            }
            Expr::Lambda { body: LambdaBody::Expr(e), .. } => {
                self.scan_expr_for_integrity(&e.node);
            }
            Expr::Lambda { body: LambdaBody::Block(stmts), .. } => {
                for s in stmts {
                    self.collect_stmt(&s.node);
                }
            }
            _ => {}
        }
    }
}

fn lint_protocol_abadi_needham(
    proto_name: &str,
    body: &[Spanned<ProtoStmt>],
    schemes: &SchemeKindTable,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut facts = AnProtoFacts {
        schemes: schemes.clone(),
        ..Default::default()
    };
    facts.collect_proto(body);
    facts.finish_integrity(schemes);

    let mut emitted: BTreeSet<(usize, usize, &'static str)> = BTreeSet::new();
    for sent in &facts.sent_exprs {
        let mut visited_vars = BTreeSet::new();
        inspect_sent_expr(
            proto_name,
            &sent.node,
            sent.span,
            &facts,
            &mut visited_vars,
            &mut emitted,
            diags,
        );
    }
}

fn inspect_sent_expr(
    proto_name: &str,
    expr: &Expr,
    span: Span,
    facts: &AnProtoFacts,
    visited_vars: &mut BTreeSet<String>,
    emitted: &mut BTreeSet<(usize, usize, &'static str)>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match expr {
        Expr::Ident(name) => {
            if visited_vars.insert(name.clone()) {
                if let Some(defs) = facts.var_defs.get(name) {
                    for def in defs {
                        inspect_sent_expr(
                            proto_name,
                            &def.node,
                            def.span,
                            facts,
                            visited_vars,
                            emitted,
                            diags,
                        );
                    }
                }
                visited_vars.remove(name);
            }
        }
        Expr::Call { callee, args, .. } => {
            // Principle 5: Encryption is not integrity (W_AN_ENC_WITHOUT_MAC)
            if is_unauthenticated_sym_enc(&callee.node, &facts.schemes) && !facts.has_integrity_protection {
                if emitted.insert((span.start, span.end, "W_AN_ENC_WITHOUT_MAC")) {
                    diags.push(
                        DiagnosticEnvelope::warning(
                            "W_AN_ENC_WITHOUT_MAC",
                            span,
                            format!(
                                "protocol '{proto_name}' sends a message encrypted with unauthenticated cipher '{}' without a companion MAC, AEAD, or signature verification (Abadi-Needham Principle 5)",
                                format_expr(&callee.node)
                            ),
                        )
                        .with_repair(
                            "Use an AEAD (`AES_GCM` or `ChaCha20_Poly1305`) or Encrypt-then-MAC (`HMAC_SHA256` / `AES_CMAC`).",
                        ),
                    );
                }
            }

            if let Some(kind) = classify_auth_enc_or_sign_call(&callee.node, &facts.schemes) {
                if args.len() >= 2 {
                    let payload_args = &args[1..];
                    let summary = summarize_payload(payload_args, facts);

                    // Principle 1 & 3: Explicit sender/responder identity (W_AN_MISSING_IDENTITY)
                    let is_auth_or_kex_tuple = summary.has_session_key
                        || (summary.is_structured_tuple && summary.has_auth_nonce);
                    if is_auth_or_kex_tuple && !summary.has_party_identity {
                        if emitted.insert((span.start, span.end, "W_AN_MISSING_IDENTITY")) {
                            diags.push(
                                DiagnosticEnvelope::warning(
                                    "W_AN_MISSING_IDENTITY",
                                    span,
                                    format!(
                                        "protocol '{proto_name}' authenticates/encrypts a key-exchange or nonce tuple via '{}' without binding any explicit party identity (Abadi-Needham Principle 1/3)",
                                        format_expr(&callee.node)
                                    ),
                                )
                                .with_repair(
                                    "Include explicit sender and responder identities inside encrypted/signed authentication messages (Abadi–Needham Principle 1/3).",
                                ),
                            );
                        }
                    }

                    // Principle 4: Freshness for session key distribution (W_AN_MISSING_FRESHNESS)
                    if kind == AuthCallKind::Encrypt
                        && facts.is_multi_round()
                        && summary.has_session_key
                        && !summary.has_freshness
                    {
                        if emitted.insert((span.start, span.end, "W_AN_MISSING_FRESHNESS")) {
                            diags.push(
                                DiagnosticEnvelope::warning(
                                    "W_AN_MISSING_FRESHNESS",
                                    span,
                                    format!(
                                        "protocol '{proto_name}' distributes a session key via '{}' without binding a fresh nonce or timestamp in the same encrypted message (Denning-Sacco stale-key replay hazard, Abadi-Needham Principle 4)",
                                        format_expr(&callee.node)
                                    ),
                                )
                                .with_repair(
                                    "Bind a fresh nonce or verified timestamp with the session key to prevent Denning–Sacco stale-key replay.",
                                ),
                            );
                        }
                    }
                }
            }

            // Recurse into arguments so nested encrypted tickets (e.g. ticket_b inside m2) are also checked.
            for a in args {
                inspect_sent_expr(
                    proto_name,
                    &a.value.node,
                    a.value.span,
                    facts,
                    visited_vars,
                    emitted,
                    diags,
                );
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                inspect_sent_expr(proto_name, &x.node, x.span, facts, visited_vars, emitted, diags);
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            inspect_sent_expr(proto_name, &lhs.node, lhs.span, facts, visited_vars, emitted, diags);
            inspect_sent_expr(proto_name, &rhs.node, rhs.span, facts, visited_vars, emitted, diags);
        }
        Expr::Unary { expr, .. } => {
            inspect_sent_expr(proto_name, &expr.node, expr.span, facts, visited_vars, emitted, diags);
        }
        Expr::IfExpr { then_expr, else_expr, .. } => {
            inspect_sent_expr(
                proto_name,
                &then_expr.node,
                then_expr.span,
                facts,
                visited_vars,
                emitted,
                diags,
            );
            inspect_sent_expr(
                proto_name,
                &else_expr.node,
                else_expr.span,
                facts,
                visited_vars,
                emitted,
                diags,
            );
        }
        _ => {}
    }
}

#[derive(Default)]
struct PayloadSummary {
    is_structured_tuple: bool,
    has_session_key: bool,
    has_auth_nonce: bool,
    has_freshness: bool,
    has_party_identity: bool,
}

fn summarize_payload(args: &[CallArg], facts: &AnProtoFacts) -> PayloadSummary {
    let mut summary = PayloadSummary::default();
    let mut visited = BTreeSet::new();
    for arg in args {
        collect_payload_facts(&arg.value.node, facts, &mut visited, &mut summary);
    }
    summary
}

fn collect_payload_facts(
    expr: &Expr,
    facts: &AnProtoFacts,
    visited: &mut BTreeSet<String>,
    summary: &mut PayloadSummary,
) {
    match expr {
        Expr::Ident(name) => {
            if is_session_key_ident(name) {
                summary.has_session_key = true;
            }
            if is_auth_nonce_ident(name) {
                summary.has_auth_nonce = true;
            }
            if is_freshness_ident(name, &facts.sampled_vars) {
                summary.has_freshness = true;
            }
            if is_party_identity_ident(name, &facts.parties) {
                summary.has_party_identity = true;
            }
            // Expand non-Enc/non-Sign local variable definitions (e.g. `pt = (nonce, k_ab)`),
            // but do NOT flatten a nested encrypted ticket into the outer message's payload.
            if visited.insert(name.clone()) {
                if let Some(defs) = facts.var_defs.get(name) {
                    for def in defs {
                        let is_nested_enc = matches!(
                            &def.node,
                            Expr::Call { callee, .. } if classify_auth_enc_or_sign_call(&callee.node, &facts.schemes).is_some()
                        );
                        if !is_nested_enc {
                            collect_payload_facts(&def.node, facts, visited, summary);
                        }
                    }
                }
                visited.remove(name);
            }
        }
        Expr::Str(s) => {
            if is_party_identity_ident(s, &facts.parties) {
                summary.has_party_identity = true;
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) => {
            if xs.len() >= 2 {
                summary.is_structured_tuple = true;
            }
            for x in xs {
                collect_payload_facts(&x.node, facts, visited, summary);
            }
        }
        Expr::Binary { op, lhs, rhs } => {
            if matches!(op, BinOp::Concat) {
                summary.is_structured_tuple = true;
            }
            collect_payload_facts(&lhs.node, facts, visited, summary);
            collect_payload_facts(&rhs.node, facts, visited, summary);
        }
        Expr::Field { base, field } => {
            if is_party_identity_ident(field, &facts.parties) {
                summary.has_party_identity = true;
            }
            if is_session_key_ident(field) {
                summary.has_session_key = true;
            }
            if is_freshness_ident(field, &facts.sampled_vars) {
                summary.has_freshness = true;
            }
            collect_payload_facts(&base.node, facts, visited, summary);
        }
        Expr::Call { callee, args, .. } => {
            // Do not merge a nested Enc/Sign call's inner payload into the outer payload.
            if classify_auth_enc_or_sign_call(&callee.node, &facts.schemes).is_none() {
                for a in args {
                    collect_payload_facts(&a.value.node, facts, visited, summary);
                }
            }
        }
        Expr::Unary { expr, .. } => collect_payload_facts(&expr.node, facts, visited, summary),
        _ => {}
    }
}

// --- W_CBCMAC_VARLEN ---

fn is_cbcmac_call(callee: &Expr) -> bool {
    let (owner, method) = split_callee_owner_method(callee);
    match (owner, method) {
        (Some("CBC_MAC" | "CBC-MAC"), m) if m != "keygen" => true,
        (None, "CBC_MAC" | "CBC-MAC") => true,
        _ => false,
    }
}

fn params_have_fixed_width(params: &[Param]) -> bool {
    params.iter().any(|p| match &p.ty {
        Some(TypeExpr::Bits(Some(_))) => true,
        Some(TypeExpr::Named { path, .. }) => path.last().is_some_and(|n| {
            matches!(n.as_str(), "Block" | "Block128" | "Bytes16" | "Bytes32")
        }),
        _ => false,
    })
}

fn check_cbcmac_in_fn(
    name: &str,
    params: &[Param],
    body: &[Spanned<Stmt>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut calls = Vec::new();
    for s in body {
        collect_cbcmac_calls_stmt(&s.node, s.span, &mut calls);
    }
    if calls.is_empty() {
        return;
    }
    if params_have_fixed_width(params) || body.iter().any(|s| stmt_has_fixed_len_check(&s.node)) {
        return;
    }
    for span in calls {
        emit_cbcmac_varlen(&format!("fn '{name}'"), span, diags);
    }
}

fn check_cbcmac_in_proto(
    name: &str,
    params: &[Param],
    body: &[Spanned<ProtoStmt>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut calls = Vec::new();
    collect_cbcmac_calls_proto(body, &mut calls);
    if calls.is_empty() {
        return;
    }
    if params_have_fixed_width(params) || proto_has_fixed_len_check(body) {
        return;
    }
    for span in calls {
        emit_cbcmac_varlen(&format!("protocol '{name}'"), span, diags);
    }
}

fn emit_cbcmac_varlen(ctx: &str, span: Span, diags: &mut Vec<DiagnosticEnvelope>) {
    diags.push(
        DiagnosticEnvelope::warning(
            "W_CBCMAC_VARLEN",
            span,
            format!(
                "CBC_MAC called in {ctx} without a fixed-length domain check; raw CBC-MAC is forgeable on variable-length messages"
            ),
        )
        .with_repair(
            "Use `AES_CMAC` or `HMAC_SHA256` for variable-length messages, or enforce a fixed message length check (e.g., `verify len(msg) == 16 else abort(\"bad_len\")`) before calling `CBC_MAC`.",
        ),
    );
}

fn collect_cbcmac_calls_proto(stmts: &[Spanned<ProtoStmt>], out: &mut Vec<Span>) {
    for item in stmts {
        match &item.node {
            ProtoStmt::State(fields) => {
                for (_, e) in fields {
                    collect_cbcmac_calls_expr(&e.node, e.span, out);
                }
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_cbcmac_calls_proto(body, out),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                for s in body {
                    collect_cbcmac_calls_stmt(&s.node, s.span, out);
                }
            }
            ProtoStmt::SendArrow { msg, .. } => collect_cbcmac_calls_expr(&msg.node, msg.span, out),
            ProtoStmt::Stmt(s) => collect_cbcmac_calls_stmt(s, item.span, out),
        }
    }
}

fn collect_cbcmac_calls_stmt(stmt: &Stmt, _span: Span, out: &mut Vec<Span>) {
    match stmt {
        Stmt::Assign { value, .. } => collect_cbcmac_calls_expr(&value.node, value.span, out),
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            collect_cbcmac_calls_expr(&cond.node, cond.span, out);
        }
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
            collect_cbcmac_calls_expr(&e.node, e.span, out);
        }
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            collect_cbcmac_calls_expr(&msg.node, msg.span, out);
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
            collect_cbcmac_calls_expr(&e.node, e.span, out);
        }
        Stmt::For { iter, body, .. } => {
            collect_cbcmac_calls_expr(&iter.node, iter.span, out);
            for s in body {
                collect_cbcmac_calls_stmt(&s.node, s.span, out);
            }
        }
        Stmt::While { cond, body, .. } => {
            collect_cbcmac_calls_expr(&cond.node, cond.span, out);
            for s in body {
                collect_cbcmac_calls_stmt(&s.node, s.span, out);
            }
        }
        Stmt::Loop { body } => {
            for s in body {
                collect_cbcmac_calls_stmt(&s.node, s.span, out);
            }
        }
        Stmt::If { cond, then_branch, else_branch } => {
            collect_cbcmac_calls_expr(&cond.node, cond.span, out);
            for s in then_branch {
                collect_cbcmac_calls_stmt(&s.node, s.span, out);
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    collect_cbcmac_calls_stmt(&s.node, s.span, out);
                }
            }
        }
        Stmt::Match { scrutinee, arms } => {
            collect_cbcmac_calls_expr(&scrutinee.node, scrutinee.span, out);
            for (_, body) in arms {
                for s in body {
                    collect_cbcmac_calls_stmt(&s.node, s.span, out);
                }
            }
        }
        _ => {}
    }
}

fn collect_cbcmac_calls_expr(expr: &Expr, span: Span, out: &mut Vec<Span>) {
    match expr {
        Expr::Call { callee, args, .. } => {
            if is_cbcmac_call(&callee.node) {
                out.push(span);
            }
            collect_cbcmac_calls_expr(&callee.node, callee.span, out);
            for a in args {
                collect_cbcmac_calls_expr(&a.value.node, a.value.span, out);
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_cbcmac_calls_expr(&lhs.node, lhs.span, out);
            collect_cbcmac_calls_expr(&rhs.node, rhs.span, out);
        }
        Expr::Unary { expr, .. } | Expr::Card(expr) => {
            collect_cbcmac_calls_expr(&expr.node, expr.span, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_cbcmac_calls_expr(&x.node, x.span, out);
            }
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            collect_cbcmac_calls_expr(&cond.node, cond.span, out);
            collect_cbcmac_calls_expr(&then_expr.node, then_expr.span, out);
            collect_cbcmac_calls_expr(&else_expr.node, else_expr.span, out);
        }
        _ => {}
    }
}

fn proto_has_fixed_len_check(stmts: &[Spanned<ProtoStmt>]) -> bool {
    stmts.iter().any(|item| match &item.node {
        ProtoStmt::ManualRound { body, .. }
        | ProtoStmt::LoopRound { body, .. }
        | ProtoStmt::Phase { body, .. } => proto_has_fixed_len_check(body),
        ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
            body.iter().any(|s| stmt_has_fixed_len_check(&s.node))
        }
        ProtoStmt::Stmt(s) => stmt_has_fixed_len_check(s),
        _ => false,
    })
}

fn stmt_has_fixed_len_check(stmt: &Stmt) -> bool {
    match stmt {
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => expr_is_fixed_len_check(&cond.node),
        Stmt::If { cond, then_branch, else_branch } => {
            expr_is_fixed_len_check(&cond.node)
                || then_branch.iter().any(|s| stmt_has_fixed_len_check(&s.node))
                || else_branch
                    .as_deref()
                    .is_some_and(|eb| eb.iter().any(|s| stmt_has_fixed_len_check(&s.node)))
        }
        Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
            body.iter().any(|s| stmt_has_fixed_len_check(&s.node))
        }
        _ => false,
    }
}

fn expr_is_fixed_len_check(expr: &Expr) -> bool {
    match expr {
        Expr::Binary { op: BinOp::Eq | BinOp::Ne, lhs, rhs } => {
            expr_mentions_len(&lhs.node) || expr_mentions_len(&rhs.node)
        }
        Expr::Binary { op: BinOp::And | BinOp::Or, lhs, rhs } => {
            expr_is_fixed_len_check(&lhs.node) || expr_is_fixed_len_check(&rhs.node)
        }
        Expr::Call { callee, .. } => matches!(
            callee_base_name(&callee.node),
            Some("fixed_len" | "check_len" | "assert_fixed_len")
        ),
        _ => false,
    }
}

fn expr_mentions_len(expr: &Expr) -> bool {
    match expr {
        Expr::Card(_) => true,
        Expr::Call { callee, .. } => matches!(
            callee_base_name(&callee.node),
            Some("len" | "length" | "byte_len" | "bit_len" | "size")
        ),
        Expr::Field { field, .. } => matches!(field.as_str(), "len" | "length" | "size"),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// 10. Linear Qubit / QReg / Note No-Cloning Static Check
//     (E_TYPE_LINEAR_USE_AFTER_MOVE)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
enum LinearStatus {
    Live,
    Consumed(Span),
}

#[derive(Clone, Default, Debug)]
struct LinearEnv {
    vars: BTreeMap<String, LinearStatus>,
}

impl LinearEnv {
    fn declare_live(&mut self, name: String) {
        self.vars.insert(name, LinearStatus::Live);
    }

    fn declare_classical(&mut self, name: &str) {
        self.vars.remove(name);
    }

    fn mark_consumed(&mut self, name: &str, span: Span) {
        if self.vars.contains_key(name) {
            self.vars.insert(name.to_string(), LinearStatus::Consumed(span));
        }
    }

    fn merge_consumed_from(&mut self, other: &LinearEnv) {
        let keys: Vec<String> = self.vars.keys().cloned().collect();
        for k in keys {
            if let Some(LinearStatus::Consumed(sp)) = other.vars.get(&k) {
                self.vars.insert(k, LinearStatus::Consumed(*sp));
            }
        }
    }

    fn merge_branches(&mut self, then_env: &LinearEnv, else_env: &LinearEnv) {
        let keys: Vec<String> = self.vars.keys().cloned().collect();
        for k in keys {
            let consumed_then = matches!(then_env.vars.get(&k), Some(LinearStatus::Consumed(_)));
            let consumed_else = matches!(else_env.vars.get(&k), Some(LinearStatus::Consumed(_)));
            if consumed_then {
                if let Some(LinearStatus::Consumed(sp)) = then_env.vars.get(&k) {
                    self.vars.insert(k, LinearStatus::Consumed(*sp));
                }
            } else if consumed_else {
                if let Some(LinearStatus::Consumed(sp)) = else_env.vars.get(&k) {
                    self.vars.insert(k, LinearStatus::Consumed(*sp));
                }
            }
        }
    }
}

fn is_linear_type(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { path, args } => {
            if path.iter().any(|seg| {
                matches!(
                    seg.as_str(),
                    "Qubit" | "QReg" | "QNote" | "QuantumNote" | "Linear" | "linear" | "QState" | "EPR" | "BellPair"
                )
            }) {
                return true;
            }
            args.iter().any(type_arg_is_linear)
        }
        TypeExpr::Tuple(elems) => elems.iter().any(is_linear_type),
        TypeExpr::Array { elem, .. } => is_linear_type(elem),
        _ => false,
    }
}

fn type_arg_is_linear(arg: &TypeArg) -> bool {
    match arg {
        TypeArg::Type(inner) => is_linear_type(inner),
        TypeArg::Named { value, .. } => type_arg_is_linear(value),
        TypeArg::Expr(_) | TypeArg::Star => false,
    }
}

fn is_linear_producer_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Call { callee, .. } => match &callee.node {
            Expr::Ident(name) => matches!(
                name.as_str(),
                "qalloc"
                    | "q_alloc"
                    | "bell_pair"
                    | "epr_pair"
                    | "q_init"
                    | "qinit"
                    | "prepare_qubit"
                    | "prepare_bb84"
                    | "Qubit"
                    | "QReg"
                    | "ket0"
                    | "ket1"
                    | "ket_plus"
                    | "ket_minus"
                    | "linear"
            ),
            Expr::Field { base, field } => {
                let base_is_quantum = matches!(
                    callee_base_name(&base.node),
                    Some("QReg" | "Qubit" | "Quantum" | "QNote" | "QuantumNote")
                );
                let field_is_alloc = matches!(
                    field.as_str(),
                    "alloc"
                        | "new"
                        | "zero"
                        | "one"
                        | "plus"
                        | "minus"
                        | "bell_pair"
                        | "epr_pair"
                        | "from_bit"
                        | "prepare"
                        | "mint"
                        | "create"
                );
                base_is_quantum && field_is_alloc
            }
            _ => false,
        },
        _ => false,
    }
}

fn is_linear_clone_call(callee: &Expr) -> bool {
    matches!(callee_base_name(callee), Some("copy" | "clone" | "dup"))
}

fn is_linear_consuming_call(callee: &Expr) -> bool {
    matches!(
        callee_base_name(callee),
        Some(
            "measure"
                | "q_measure"
                | "qmeasure"
                | "measure_basis"
                | "measure_all"
                | "q_discard"
                | "qdiscard"
                | "discard"
                | "drop"
                | "consume"
                | "spend"
                | "nullify"
                | "burn"
                | "send"
                | "q_send"
                | "transfer"
                | "copy"
                | "clone"
                | "dup"
        )
    )
}

fn is_linear_readonly_query_call(callee: &Expr) -> bool {
    matches!(callee_base_name(callee), Some("len" | "width" | "size" | "dim"))
}

fn emit_linear_use_after_move(
    var: &str,
    span: Span,
    reason: &str,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    diags.push(
        DiagnosticEnvelope::error(
            "E_TYPE_LINEAR_USE_AFTER_MOVE",
            OvenVerdict::Raw,
            span,
            format!(
                "linear quantum/resource variable '{var}' cannot be reused or cloned ({reason})"
            ),
        )
        .with_cause(BurnCause::SyntaxOrTypeError)
        .with_repair(format!(
            "Quantum No-Cloning Theorem forbids duplicating linear state '{var}': consume '{var}' at most once (measure, send, or discard), allocate a fresh qubit/register via `qalloc(...)` / `QReg.alloc(...)`, or measure into a classical variable before reusing."
        )),
    );
}

fn check_linear_quantum_decls(decls: &[&Spanned<TopDecl>], diags: &mut Vec<DiagnosticEnvelope>) {
    for decl in decls {
        match &decl.node {
            TopDecl::Fn { params, body, .. } => {
                let mut env = LinearEnv::default();
                for p in params {
                    if p.ty.as_ref().is_some_and(is_linear_type) {
                        env.declare_live(p.name.clone());
                    }
                }
                check_linear_stmts(body, &mut env, diags);
            }
            TopDecl::Protocol { params, body, .. }
            | TopDecl::Functionality { params, body, .. } => {
                let mut shared_env = LinearEnv::default();
                for p in params {
                    if p.ty.as_ref().is_some_and(is_linear_type) {
                        shared_env.declare_live(p.name.clone());
                    }
                }
                let mut party_envs: BTreeMap<String, LinearEnv> = BTreeMap::new();
                check_linear_proto(body, &mut shared_env, &mut party_envs, diags);
            }
            TopDecl::Game { params, patches, body, .. } => {
                let mut env = LinearEnv::default();
                for p in params {
                    if p.ty.as_ref().is_some_and(is_linear_type) {
                        env.declare_live(p.name.clone());
                    }
                }
                for p in patches {
                    if let GamePatch::OnHandler { body: hb, .. } = &p.node {
                        let mut henv = env.clone();
                        check_linear_stmts(hb, &mut henv, diags);
                    } else if let GamePatch::Stmt(s) = &p.node {
                        check_linear_stmt(s, p.span, &mut env, diags);
                    }
                }
                check_linear_stmts(body, &mut env, diags);
            }
            TopDecl::Reduction { params, body, .. } => {
                let mut env = LinearEnv::default();
                for p in params {
                    if p.ty.as_ref().is_some_and(is_linear_type) {
                        env.declare_live(p.name.clone());
                    }
                }
                check_linear_stmts(body, &mut env, diags);
            }
            TopDecl::Simulator { body, .. }
            | TopDecl::Oracle { body, .. }
            | TopDecl::Stub { body, .. }
            | TopDecl::Assumption { body, .. }
            | TopDecl::Test { body, .. }
            | TopDecl::Property { body, .. }
            | TopDecl::Bench { body, .. } => {
                let mut env = LinearEnv::default();
                check_linear_stmts(body, &mut env, diags);
            }
            TopDecl::Scenario { attacks, steps, .. } => {
                for atk in attacks {
                    let mut env = LinearEnv::default();
                    check_linear_stmts(&atk.node.body, &mut env, diags);
                }
                let mut env = LinearEnv::default();
                check_linear_stmts(steps, &mut env, diags);
            }
            TopDecl::Stmt(s) => {
                let mut env = LinearEnv::default();
                check_linear_stmt(s, decl.span, &mut env, diags);
            }
            _ => {}
        }
    }
}

fn check_linear_proto(
    stmts: &[Spanned<ProtoStmt>],
    shared_env: &mut LinearEnv,
    party_envs: &mut BTreeMap<String, LinearEnv>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for item in stmts {
        match &item.node {
            ProtoStmt::State(fields) => {
                for (name, e) in fields {
                    let mut used = Vec::new();
                    let mut seen = BTreeSet::new();
                    check_linear_expr(&e.node, e.span, shared_env, &mut seen, &mut used, true, diags);
                    for (v, sp) in &used {
                        shared_env.mark_consumed(v, *sp);
                    }
                    if is_linear_producer_expr(&e.node) || !used.is_empty() {
                        shared_env.declare_live(name.clone());
                    }
                }
            }
            ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                check_linear_proto(body, shared_env, party_envs, diags);
            }
            ProtoStmt::LoopRound { body, .. } => {
                let outer_shared_live: BTreeSet<String> = shared_env
                    .vars
                    .iter()
                    .filter_map(|(k, v)| matches!(v, LinearStatus::Live).then(|| k.clone()))
                    .collect();
                let outer_party_live: BTreeMap<String, BTreeSet<String>> = party_envs
                    .iter()
                    .map(|(p, env)| {
                        let live = env
                            .vars
                            .iter()
                            .filter_map(|(k, v)| matches!(v, LinearStatus::Live).then(|| k.clone()))
                            .collect();
                        (p.clone(), live)
                    })
                    .collect();
                check_linear_proto(body, shared_env, party_envs, diags);
                for v in &outer_shared_live {
                    if let Some(LinearStatus::Consumed(sp)) = shared_env.vars.get(v) {
                        emit_linear_use_after_move(
                            v,
                            *sp,
                            "linear quantum value from outer scope cannot be consumed inside a repeatable loop round",
                            diags,
                        );
                    }
                }
                for (p, live_set) in &outer_party_live {
                    if let Some(penv) = party_envs.get(p) {
                        for v in live_set {
                            if let Some(LinearStatus::Consumed(sp)) = penv.vars.get(v) {
                                emit_linear_use_after_move(
                                    v,
                                    *sp,
                                    "linear quantum value from outer scope cannot be consumed inside a repeatable loop round",
                                    diags,
                                );
                            }
                        }
                    }
                }
            }
            ProtoStmt::PartyBlock { party, body } => {
                let env = party_envs
                    .entry(party.clone())
                    .or_insert_with(|| shared_env.clone());
                check_linear_stmts(body, env, diags);
            }
            ProtoStmt::SendArrow { from, to, msg } => {
                let from_env = party_envs
                    .entry(from.clone())
                    .or_insert_with(|| shared_env.clone());
                let mut seen = BTreeSet::new();
                let mut used = Vec::new();
                check_linear_expr(&msg.node, msg.span, from_env, &mut seen, &mut used, true, diags);
                for (v, sp) in &used {
                    from_env.mark_consumed(v, *sp);
                }
                // Linear quantum resources transferred over `from -> to` become live at receiver `to`.
                if !used.is_empty() {
                    let to_env = party_envs
                        .entry(to.clone())
                        .or_insert_with(|| shared_env.clone());
                    for (v, _) in &used {
                        to_env.declare_live(v.clone());
                    }
                }
            }
            ProtoStmt::OnHandler { body, .. } => {
                let mut env = shared_env.clone();
                check_linear_stmts(body, &mut env, diags);
            }
            ProtoStmt::Stmt(s) => {
                check_linear_stmt(s, item.span, shared_env, diags);
            }
        }
    }
}

fn check_linear_stmts(
    stmts: &[Spanned<Stmt>],
    env: &mut LinearEnv,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for s in stmts {
        check_linear_stmt(&s.node, s.span, env, diags);
    }
}

fn check_linear_stmt(
    stmt: &Stmt,
    _span: Span,
    env: &mut LinearEnv,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match stmt {
        Stmt::Assign { pattern, ty, value } => {
            let is_consuming = matches!(&value.node, Expr::Call { callee, .. } if is_linear_consuming_call(&callee.node));
            let is_readonly = matches!(&value.node, Expr::Call { callee, .. } if is_linear_readonly_query_call(&callee.node));
            let is_producer = is_linear_producer_expr(&value.node);
            let ty_is_linear = ty.as_ref().is_some_and(is_linear_type);

            let consume_rhs = !is_readonly;
            let mut seen = BTreeSet::new();
            let mut used = Vec::new();
            check_linear_expr(
                &value.node,
                value.span,
                env,
                &mut seen,
                &mut used,
                consume_rhs,
                diags,
            );
            for (v, sp) in &used {
                env.mark_consumed(v, *sp);
            }

            let mut bound = Vec::new();
            collect_pattern_idents(pattern, &mut bound);
            let result_is_linear = ty_is_linear || is_producer || (!is_consuming && !is_readonly && !used.is_empty());
            for name in bound {
                if result_is_linear {
                    env.declare_live(name);
                } else {
                    env.declare_classical(&name);
                }
            }
        }
        Stmt::Sample { pattern, dist } => {
            let mut seen = BTreeSet::new();
            let mut used = Vec::new();
            check_linear_expr(&dist.node, dist.span, env, &mut seen, &mut used, false, diags);
            for (v, sp) in &used {
                env.mark_consumed(v, *sp);
            }
            let mut bound = Vec::new();
            collect_pattern_idents(pattern, &mut bound);
            if is_linear_producer_expr(&dist.node) {
                for name in bound {
                    env.declare_live(name);
                }
            } else {
                for name in bound {
                    env.declare_classical(&name);
                }
            }
        }
        Stmt::Send { msg, .. }
        | Stmt::Deliver { msg, .. }
        | Stmt::Output(msg)
        | Stmt::Yield(msg) => {
            let mut seen = BTreeSet::new();
            let mut used = Vec::new();
            check_linear_expr(&msg.node, msg.span, env, &mut seen, &mut used, true, diags);
            for (v, sp) in &used {
                env.mark_consumed(v, *sp);
            }
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
            let mut seen = BTreeSet::new();
            let mut used = Vec::new();
            check_linear_expr(&e.node, e.span, env, &mut seen, &mut used, true, diags);
            for (v, sp) in &used {
                env.mark_consumed(v, *sp);
            }
        }
        Stmt::Expr(e) => {
            let mut seen = BTreeSet::new();
            let mut used = Vec::new();
            check_linear_expr(&e.node, e.span, env, &mut seen, &mut used, false, diags);
            for (v, sp) in &used {
                env.mark_consumed(v, *sp);
            }
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            let mut seen = BTreeSet::new();
            let mut used = Vec::new();
            check_linear_expr(&cond.node, cond.span, env, &mut seen, &mut used, false, diags);
            for (v, sp) in &used {
                env.mark_consumed(v, *sp);
            }
        }
        Stmt::If { cond, then_branch, else_branch } => {
            let mut seen = BTreeSet::new();
            let mut used = Vec::new();
            check_linear_expr(&cond.node, cond.span, env, &mut seen, &mut used, false, diags);
            for (v, sp) in &used {
                env.mark_consumed(v, *sp);
            }
            let mut then_env = env.clone();
            check_linear_stmts(then_branch, &mut then_env, diags);
            let mut else_env = env.clone();
            if let Some(eb) = else_branch {
                check_linear_stmts(eb, &mut else_env, diags);
            }
            env.merge_branches(&then_env, &else_env);
        }
        Stmt::Match { scrutinee, arms } => {
            let mut seen = BTreeSet::new();
            let mut used = Vec::new();
            check_linear_expr(
                &scrutinee.node,
                scrutinee.span,
                env,
                &mut seen,
                &mut used,
                false,
                diags,
            );
            for (v, sp) in &used {
                env.mark_consumed(v, *sp);
            }
            let mut merged = env.clone();
            for (_, body) in arms {
                let mut arm_env = env.clone();
                check_linear_stmts(body, &mut arm_env, diags);
                merged.merge_branches(&arm_env, env);
            }
            *env = merged;
        }
        Stmt::For { iter, body, .. } => {
            let mut seen = BTreeSet::new();
            let mut used = Vec::new();
            check_linear_expr(&iter.node, iter.span, env, &mut seen, &mut used, false, diags);
            for (v, sp) in &used {
                env.mark_consumed(v, *sp);
            }
            let outer_live: BTreeSet<String> = env
                .vars
                .iter()
                .filter_map(|(k, v)| matches!(v, LinearStatus::Live).then(|| k.clone()))
                .collect();
            let mut body_env = env.clone();
            check_linear_stmts(body, &mut body_env, diags);
            for v in &outer_live {
                if let Some(LinearStatus::Consumed(sp)) = body_env.vars.get(v) {
                    emit_linear_use_after_move(
                        v,
                        *sp,
                        "linear quantum value from outer scope cannot be consumed inside a repeatable loop",
                        diags,
                    );
                }
            }
            env.merge_consumed_from(&body_env);
        }
        Stmt::While { cond, body, .. } => {
            let mut seen = BTreeSet::new();
            let mut used = Vec::new();
            check_linear_expr(&cond.node, cond.span, env, &mut seen, &mut used, false, diags);
            for (v, sp) in &used {
                env.mark_consumed(v, *sp);
            }
            let outer_live: BTreeSet<String> = env
                .vars
                .iter()
                .filter_map(|(k, v)| matches!(v, LinearStatus::Live).then(|| k.clone()))
                .collect();
            let mut body_env = env.clone();
            check_linear_stmts(body, &mut body_env, diags);
            for v in &outer_live {
                if let Some(LinearStatus::Consumed(sp)) = body_env.vars.get(v) {
                    emit_linear_use_after_move(
                        v,
                        *sp,
                        "linear quantum value from outer scope cannot be consumed inside a repeatable loop",
                        diags,
                    );
                }
            }
            env.merge_consumed_from(&body_env);
        }
        Stmt::Loop { body } => {
            let outer_live: BTreeSet<String> = env
                .vars
                .iter()
                .filter_map(|(k, v)| matches!(v, LinearStatus::Live).then(|| k.clone()))
                .collect();
            let mut body_env = env.clone();
            check_linear_stmts(body, &mut body_env, diags);
            for v in &outer_live {
                if let Some(LinearStatus::Consumed(sp)) = body_env.vars.get(v) {
                    emit_linear_use_after_move(
                        v,
                        *sp,
                        "linear quantum value from outer scope cannot be consumed inside a repeatable loop",
                        diags,
                    );
                }
            }
            env.merge_consumed_from(&body_env);
        }
        _ => {}
    }
}

fn check_linear_expr(
    expr: &Expr,
    span: Span,
    env: &LinearEnv,
    seen_in_expr: &mut BTreeSet<String>,
    to_consume: &mut Vec<(String, Span)>,
    consume_here: bool,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match expr {
        Expr::Ident(name) => match env.vars.get(name) {
            Some(LinearStatus::Consumed(_)) => {
                emit_linear_use_after_move(
                    name,
                    span,
                    "variable was already moved or consumed by an earlier operation",
                    diags,
                );
            }
            Some(LinearStatus::Live) => {
                if !seen_in_expr.insert(name.clone()) {
                    emit_linear_use_after_move(
                        name,
                        span,
                        "duplicate use in the same expression violates linear no-cloning",
                        diags,
                    );
                }
                if consume_here {
                    to_consume.push((name.clone(), span));
                }
            }
            None => {}
        },
        Expr::Call { callee, using, args } => {
            if is_linear_clone_call(&callee.node) {
                for a in args {
                    let mut idents = BTreeSet::new();
                    collect_expr_idents(&a.value.node, &mut idents);
                    for id in idents {
                        if env.vars.contains_key(&id) {
                            emit_linear_use_after_move(
                                &id,
                                a.value.span,
                                "explicit copy/clone of a linear quantum register is forbidden",
                                diags,
                            );
                            to_consume.push((id, a.value.span));
                        }
                    }
                }
                return;
            }
            let child_consume = consume_here || is_linear_consuming_call(&callee.node);
            check_linear_expr(
                &callee.node,
                callee.span,
                env,
                seen_in_expr,
                to_consume,
                false,
                diags,
            );
            for (_, e) in using {
                check_linear_expr(&e.node, e.span, env, seen_in_expr, to_consume, false, diags);
            }
            for a in args {
                check_linear_expr(
                    &a.value.node,
                    a.value.span,
                    env,
                    seen_in_expr,
                    to_consume,
                    child_consume,
                    diags,
                );
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                check_linear_expr(
                    &x.node,
                    x.span,
                    env,
                    seen_in_expr,
                    to_consume,
                    consume_here,
                    diags,
                );
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            check_linear_expr(
                &lhs.node,
                lhs.span,
                env,
                seen_in_expr,
                to_consume,
                consume_here,
                diags,
            );
            check_linear_expr(
                &rhs.node,
                rhs.span,
                env,
                seen_in_expr,
                to_consume,
                consume_here,
                diags,
            );
        }
        Expr::Unary { expr: inner, .. }
        | Expr::InlineSample(inner)
        | Expr::Card(inner)
        | Expr::Prob(inner) => {
            check_linear_expr(
                &inner.node,
                inner.span,
                env,
                seen_in_expr,
                to_consume,
                consume_here,
                diags,
            );
        }
        Expr::Field { base, .. } => {
            check_linear_expr(
                &base.node,
                base.span,
                env,
                seen_in_expr,
                to_consume,
                consume_here,
                diags,
            );
        }
        Expr::Index { base, index } => {
            check_linear_expr(
                &base.node,
                base.span,
                env,
                seen_in_expr,
                to_consume,
                consume_here,
                diags,
            );
            check_linear_expr(
                &index.node,
                index.span,
                env,
                seen_in_expr,
                to_consume,
                false,
                diags,
            );
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            check_linear_expr(
                &cond.node,
                cond.span,
                env,
                seen_in_expr,
                to_consume,
                false,
                diags,
            );
            let mut seen_then = seen_in_expr.clone();
            let mut seen_else = seen_in_expr.clone();
            check_linear_expr(
                &then_expr.node,
                then_expr.span,
                env,
                &mut seen_then,
                to_consume,
                consume_here,
                diags,
            );
            check_linear_expr(
                &else_expr.node,
                else_expr.span,
                env,
                &mut seen_else,
                to_consume,
                consume_here,
                diags,
            );
        }
        Expr::Lambda { params, body } => {
            let mut shadowed: BTreeSet<String> = params.iter().map(|p| p.name.clone()).collect();
            let mut captured = Vec::new();
            collect_lambda_free_idents(body, &mut shadowed, &mut captured);
            let mut reported = BTreeSet::new();
            for (id, use_span) in captured {
                if env.vars.contains_key(&id) && reported.insert(id.clone()) {
                    emit_linear_use_after_move(
                        &id,
                        use_span,
                        "linear quantum value from outer scope cannot be captured inside a closure",
                        diags,
                    );
                }
            }

            let mut local = LinearEnv::default();
            for p in params {
                if p.ty.as_ref().is_some_and(is_linear_type) {
                    local.declare_live(p.name.clone());
                } else {
                    local.declare_classical(&p.name);
                }
            }
            match body {
                LambdaBody::Expr(e) => {
                    let mut lseen = BTreeSet::new();
                    let mut lused = Vec::new();
                    check_linear_expr(&e.node, e.span, &local, &mut lseen, &mut lused, true, diags);
                }
                LambdaBody::Block(stmts) => check_linear_stmts(stmts, &mut local, diags),
            }
        }
        _ => {}
    }
}

fn collect_lambda_free_idents(
    body: &LambdaBody,
    shadowed: &mut BTreeSet<String>,
    out: &mut Vec<(String, Span)>,
) {
    match body {
        LambdaBody::Expr(e) => collect_expr_free_idents(&e.node, e.span, shadowed, out),
        LambdaBody::Block(stmts) => collect_stmts_free_idents(stmts, shadowed, out),
    }
}

fn collect_stmts_free_idents(
    stmts: &[Spanned<Stmt>],
    shadowed: &mut BTreeSet<String>,
    out: &mut Vec<(String, Span)>,
) {
    let mut local_shadow = shadowed.clone();
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, value, .. } => {
                collect_expr_free_idents(&value.node, value.span, &local_shadow, out);
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                local_shadow.extend(bound);
            }
            Stmt::Sample { pattern, dist } => {
                collect_expr_free_idents(&dist.node, dist.span, &local_shadow, out);
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                local_shadow.extend(bound);
            }
            Stmt::Recv { pattern, source, .. } => {
                collect_expr_free_idents(&source.node, source.span, &local_shadow, out);
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                local_shadow.extend(bound);
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                collect_expr_free_idents(&cond.node, cond.span, &local_shadow, out);
            }
            Stmt::Send { msg, .. }
            | Stmt::Deliver { msg, .. }
            | Stmt::Output(msg)
            | Stmt::Yield(msg)
            | Stmt::Expr(msg) => {
                collect_expr_free_idents(&msg.node, msg.span, &local_shadow, out);
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                collect_expr_free_idents(&e.node, e.span, &local_shadow, out);
            }
            Stmt::Print(es) | Stmt::Log(es) => {
                for e in es {
                    collect_expr_free_idents(&e.node, e.span, &local_shadow, out);
                }
            }
            Stmt::If { cond, then_branch, else_branch } => {
                collect_expr_free_idents(&cond.node, cond.span, &local_shadow, out);
                collect_stmts_free_idents(then_branch, &mut local_shadow, out);
                if let Some(eb) = else_branch {
                    collect_stmts_free_idents(eb, &mut local_shadow, out);
                }
            }
            Stmt::Match { scrutinee, arms } => {
                collect_expr_free_idents(&scrutinee.node, scrutinee.span, &local_shadow, out);
                for (pat, body) in arms {
                    let mut arm_shadow = local_shadow.clone();
                    let mut bound = Vec::new();
                    collect_pattern_idents(pat, &mut bound);
                    arm_shadow.extend(bound);
                    collect_stmts_free_idents(body, &mut arm_shadow, out);
                }
            }
            Stmt::For { var, iter, body, .. } => {
                collect_expr_free_idents(&iter.node, iter.span, &local_shadow, out);
                let mut loop_shadow = local_shadow.clone();
                let mut bound = Vec::new();
                collect_pattern_idents(var, &mut bound);
                loop_shadow.extend(bound);
                collect_stmts_free_idents(body, &mut loop_shadow, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_expr_free_idents(&cond.node, cond.span, &local_shadow, out);
                collect_stmts_free_idents(body, &mut local_shadow, out);
            }
            Stmt::Loop { body } => {
                collect_stmts_free_idents(body, &mut local_shadow, out);
            }
            _ => {}
        }
    }
}

fn collect_expr_free_idents(
    expr: &Expr,
    span: Span,
    shadowed: &BTreeSet<String>,
    out: &mut Vec<(String, Span)>,
) {
    match expr {
        Expr::Ident(name) => {
            if !shadowed.contains(name) {
                out.push((name.clone(), span));
            }
        }
        Expr::Call { callee, using, args } => {
            collect_expr_free_idents(&callee.node, callee.span, shadowed, out);
            for (_, e) in using {
                collect_expr_free_idents(&e.node, e.span, shadowed, out);
            }
            for a in args {
                collect_expr_free_idents(&a.value.node, a.value.span, shadowed, out);
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_free_idents(&lhs.node, lhs.span, shadowed, out);
            collect_expr_free_idents(&rhs.node, rhs.span, shadowed, out);
        }
        Expr::Unary { expr: inner, .. }
        | Expr::InlineSample(inner)
        | Expr::Card(inner)
        | Expr::Prob(inner) => {
            collect_expr_free_idents(&inner.node, inner.span, shadowed, out);
        }
        Expr::Field { base, .. } => {
            collect_expr_free_idents(&base.node, base.span, shadowed, out);
        }
        Expr::Index { base, index } => {
            collect_expr_free_idents(&base.node, base.span, shadowed, out);
            collect_expr_free_idents(&index.node, index.span, shadowed, out);
        }
        Expr::Slice { base, start, end } => {
            collect_expr_free_idents(&base.node, base.span, shadowed, out);
            if let Some(s) = start {
                collect_expr_free_idents(&s.node, s.span, shadowed, out);
            }
            if let Some(e) = end {
                collect_expr_free_idents(&e.node, e.span, shadowed, out);
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_expr_free_idents(&x.node, x.span, shadowed, out);
            }
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                collect_expr_free_idents(&k.node, k.span, shadowed, out);
                collect_expr_free_idents(&v.node, v.span, shadowed, out);
            }
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            collect_expr_free_idents(&cond.node, cond.span, shadowed, out);
            collect_expr_free_idents(&then_expr.node, then_expr.span, shadowed, out);
            collect_expr_free_idents(&else_expr.node, else_expr.span, shadowed, out);
        }
        Expr::Range { start, end, .. } => {
            collect_expr_free_idents(&start.node, start.span, shadowed, out);
            collect_expr_free_idents(&end.node, end.span, shadowed, out);
        }
        Expr::ListComp { elem, var, iter, filter }
        | Expr::SetComp { elem, var, iter, filter } => {
            collect_expr_free_idents(&iter.node, iter.span, shadowed, out);
            let mut inner_shadow = shadowed.clone();
            let mut bound = Vec::new();
            collect_pattern_idents(var, &mut bound);
            inner_shadow.extend(bound);
            collect_expr_free_idents(&elem.node, elem.span, &inner_shadow, out);
            if let Some(f) = filter {
                collect_expr_free_idents(&f.node, f.span, &inner_shadow, out);
            }
        }
        Expr::Lambda { params, body } => {
            let mut inner_shadow = shadowed.clone();
            for p in params {
                inner_shadow.insert(p.name.clone());
            }
            collect_lambda_free_idents(body, &mut inner_shadow, out);
        }
        _ => {}
    }
}

// ===========================================================================
// 11. Match Exhaustiveness on Enums & Non-Dropped verify* Checks
// ===========================================================================

struct EnumCheckCtx {
    level: Level,
    enums: BTreeMap<String, Vec<String>>,
    variant_to_enums: BTreeMap<String, Vec<String>>,
    unit_fns: BTreeSet<String>,
}

fn type_expr_enum_name(ty: &TypeExpr) -> Option<&str> {
    match ty {
        TypeExpr::Named { path, .. } => path.last().map(String::as_str),
        _ => None,
    }
}

fn is_unit_type(ty: &Option<TypeExpr>) -> bool {
    match ty {
        None => true,
        Some(TypeExpr::Named { path, .. }) => {
            path.last().is_some_and(|t| t == "Unit" || t == "Void")
        }
        Some(TypeExpr::Tuple(xs)) if xs.is_empty() => true,
        _ => false,
    }
}

fn is_verify_result_fn_name(name: &str) -> bool {
    matches!(
        name,
        "verify"
            | "verify_sig"
            | "verify_signature"
            | "verify_proof"
            | "verify_zkp"
            | "verify_mac"
            | "verify_tag"
            | "verify_cert"
            | "verify_cert_chain"
            | "verify_open"
            | "verify_opening"
            | "verify_commitment"
            | "verify_transcript"
            | "check_sig"
            | "check_proof"
            | "zkpVfy"
            | "zkp_vfy"
            | "decaps_verify"
    ) || name.starts_with("verify_")
        || name.ends_with("_verify")
}

fn check_match_exhaustiveness_and_dropped_verify(
    ir: &TypedIr,
    decls: &[&Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut enums: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut variant_to_enums: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut unit_fns: BTreeSet<String> = BTreeSet::new();

    for decl in decls {
        match &decl.node {
            TopDecl::Enum { name, variants, .. } => {
                let vnames: Vec<String> = variants.iter().map(|(v, _)| v.clone()).collect();
                for v in &vnames {
                    variant_to_enums.entry(v.clone()).or_default().push(name.clone());
                }
                enums.insert(name.clone(), vnames);
            }
            TopDecl::Fn { name, ret, .. } => {
                if is_unit_type(ret) {
                    unit_fns.insert(name.clone());
                }
            }
            _ => {}
        }
    }

    let ctx = EnumCheckCtx {
        level: ir.level,
        enums,
        variant_to_enums,
        unit_fns,
    };

    for decl in decls {
        match &decl.node {
            TopDecl::Fn { params, ret, body, .. } => {
                let mut var_enums = BTreeMap::new();
                for p in params {
                    if let Some(ty) = &p.ty {
                        if let Some(en) = type_expr_enum_name(ty) {
                            if ctx.enums.contains_key(en) {
                                var_enums.insert(p.name.clone(), en.to_string());
                            }
                        }
                    }
                }
                let allow_tail_expr = !is_unit_type(ret);
                check_stmts_match_and_verify(body, &ctx, &mut var_enums, allow_tail_expr, diags);
            }
            TopDecl::Protocol { params, body, .. }
            | TopDecl::Functionality { params, body, .. } => {
                let mut var_enums = BTreeMap::new();
                for p in params {
                    if let Some(ty) = &p.ty {
                        if let Some(en) = type_expr_enum_name(ty) {
                            if ctx.enums.contains_key(en) {
                                var_enums.insert(p.name.clone(), en.to_string());
                            }
                        }
                    }
                }
                check_proto_match_and_verify(body, &ctx, &mut var_enums, diags);
            }
            TopDecl::Game { params, patches, body, .. } => {
                let mut var_enums = BTreeMap::new();
                for p in params {
                    if let Some(ty) = &p.ty {
                        if let Some(en) = type_expr_enum_name(ty) {
                            if ctx.enums.contains_key(en) {
                                var_enums.insert(p.name.clone(), en.to_string());
                            }
                        }
                    }
                }
                for patch in patches {
                    match &patch.node {
                        GamePatch::OnHandler { body: hb, .. } => {
                            let mut hvars = var_enums.clone();
                            check_stmts_match_and_verify(hb, &ctx, &mut hvars, false, diags);
                        }
                        GamePatch::Stmt(s) => {
                            let slice = [Spanned::new(s.clone(), patch.span)];
                            check_stmts_match_and_verify(&slice, &ctx, &mut var_enums, false, diags);
                        }
                        _ => {}
                    }
                }
                check_stmts_match_and_verify(body, &ctx, &mut var_enums, false, diags);
            }
            TopDecl::Reduction { params, body, .. } => {
                let mut var_enums = BTreeMap::new();
                for p in params {
                    if let Some(ty) = &p.ty {
                        if let Some(en) = type_expr_enum_name(ty) {
                            if ctx.enums.contains_key(en) {
                                var_enums.insert(p.name.clone(), en.to_string());
                            }
                        }
                    }
                }
                check_stmts_match_and_verify(body, &ctx, &mut var_enums, false, diags);
            }
            TopDecl::Simulator { body, .. }
            | TopDecl::Oracle { body, .. }
            | TopDecl::Stub { body, .. }
            | TopDecl::Test { body, .. }
            | TopDecl::Property { body, .. } => {
                let mut var_enums = BTreeMap::new();
                check_stmts_match_and_verify(body, &ctx, &mut var_enums, false, diags);
            }
            TopDecl::Stmt(s) => {
                let mut var_enums = BTreeMap::new();
                let slice = [Spanned::new(s.clone(), decl.span)];
                check_stmts_match_and_verify(&slice, &ctx, &mut var_enums, false, diags);
            }
            _ => {}
        }
    }
}

fn check_proto_match_and_verify(
    stmts: &[Spanned<ProtoStmt>],
    ctx: &EnumCheckCtx,
    var_enums: &mut BTreeMap<String, String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for item in stmts {
        match &item.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                check_proto_match_and_verify(body, ctx, var_enums, diags);
            }
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                let mut local = var_enums.clone();
                check_stmts_match_and_verify(body, ctx, &mut local, false, diags);
            }
            ProtoStmt::Stmt(s) => {
                let slice = [Spanned::new(s.clone(), item.span)];
                check_stmts_match_and_verify(&slice, ctx, var_enums, false, diags);
            }
            _ => {}
        }
    }
}

fn check_stmts_match_and_verify(
    stmts: &[Spanned<Stmt>],
    ctx: &EnumCheckCtx,
    var_enums: &mut BTreeMap<String, String>,
    allow_tail_expr: bool,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let last_idx = stmts.len().saturating_sub(1);
    for (idx, s) in stmts.iter().enumerate() {
        let is_tail = allow_tail_expr && idx == last_idx;
        match &s.node {
            Stmt::Assign { pattern, ty, value } => {
                if let Pattern::Ident(name) = pattern {
                    if let Some(en) = ty.as_ref().and_then(type_expr_enum_name) {
                        if ctx.enums.contains_key(en) {
                            var_enums.insert(name.clone(), en.to_string());
                        }
                    } else if let Expr::Field { base, field } = &value.node {
                        if let Expr::Ident(b) = &base.node {
                            if ctx
                                .enums
                                .get(b)
                                .is_some_and(|vs| vs.iter().any(|v| v == field))
                            {
                                var_enums.insert(name.clone(), b.clone());
                            }
                        }
                    }
                }
            }
            Stmt::Expr(e) if !is_tail => {
                if let Expr::Call { callee, .. } = &e.node {
                    let leaf_opt = match &callee.node {
                        Expr::Ident(name) => {
                            if ctx.unit_fns.contains(name) {
                                None
                            } else {
                                Some(name.as_str())
                            }
                        }
                        Expr::Field { field, .. } => Some(field.as_str()),
                        _ => None,
                    };
                    if let Some(leaf) = leaf_opt {
                        if is_verify_result_fn_name(leaf) {
                            let call_str = format_expr(&e.node);
                            let msg = format!(
                                "verification call '{call_str}' discards its boolean result; a failed check will silently continue"
                            );
                            let repair = format!(
                                "Check the verification result explicitly: `verify {call_str} else abort(\"verification_failed\")` or bind it with `ok = {call_str}`."
                            );
                            if matches!(ctx.level, Level::L2 | Level::L3) {
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_DROPPED_VERIFY",
                                        OvenVerdict::Underbaked,
                                        e.span,
                                        msg,
                                    )
                                    .with_cause(BurnCause::SyntaxOrTypeError)
                                    .with_repair(repair),
                                );
                            } else {
                                diags.push(
                                    DiagnosticEnvelope::warning("W_DROPPED_VERIFY", e.span, msg)
                                        .with_repair(repair),
                                );
                            }
                        }
                    }
                }
            }
            Stmt::Match { scrutinee, arms } => {
                check_match_exhaustiveness(scrutinee, arms, s.span, ctx, var_enums, diags);
                for (_, arm_body) in arms {
                    let mut arm_vars = var_enums.clone();
                    check_stmts_match_and_verify(arm_body, ctx, &mut arm_vars, is_tail, diags);
                }
            }
            Stmt::If { then_branch, else_branch, .. } => {
                let mut tv = var_enums.clone();
                check_stmts_match_and_verify(then_branch, ctx, &mut tv, is_tail, diags);
                if let Some(eb) = else_branch {
                    let mut ev = var_enums.clone();
                    check_stmts_match_and_verify(eb, ctx, &mut ev, is_tail, diags);
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                let mut lv = var_enums.clone();
                check_stmts_match_and_verify(body, ctx, &mut lv, false, diags);
            }
            _ => {}
        }
    }
}

fn check_match_exhaustiveness(
    scrutinee: &Spanned<Expr>,
    arms: &[(Pattern, Vec<Spanned<Stmt>>)],
    stmt_span: Span,
    ctx: &EnumCheckCtx,
    var_enums: &BTreeMap<String, String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    if ctx.enums.is_empty() {
        return;
    }

    // 1. Infer enum type from scrutinee variable type, or from enum-qualified patterns in arms.
    let mut target_enum: Option<&str> = None;
    if let Expr::Ident(v) = &scrutinee.node {
        if let Some(en) = var_enums.get(v) {
            target_enum = Some(en.as_str());
        }
    }
    if target_enum.is_none() {
        for (pat, _) in arms {
            match pat {
                Pattern::Field { base, .. } if ctx.enums.contains_key(base) => {
                    target_enum = Some(base.as_str());
                    break;
                }
                Pattern::Constructor { name, .. } => {
                    if let Some((base, _)) = name.split_once('.') {
                        if ctx.enums.contains_key(base) {
                            target_enum = Some(base);
                            break;
                        }
                    } else if let Some(cands) = ctx.variant_to_enums.get(name) {
                        if cands.len() == 1 {
                            target_enum = Some(cands[0].as_str());
                            break;
                        }
                    }
                }
                Pattern::Ident(name) => {
                    if let Some(cands) = ctx.variant_to_enums.get(name) {
                        if cands.len() == 1 {
                            target_enum = Some(cands[0].as_str());
                            break;
                        }
                    }
                }
                _ => {}
            }
        }
    }

    let Some(enum_name) = target_enum else {
        return;
    };
    let Some(all_variants) = ctx.enums.get(enum_name) else {
        return;
    };

    let mut has_catch_all = false;
    let mut covered: BTreeSet<String> = BTreeSet::new();

    for (pat, _) in arms {
        match pat {
            Pattern::Wildcard => {
                has_catch_all = true;
            }
            Pattern::Field { base, field } if base == enum_name => {
                covered.insert(field.clone());
            }
            Pattern::Constructor { name, .. } => {
                if let Some((base, var)) = name.split_once('.') {
                    if base == enum_name {
                        covered.insert(var.to_string());
                    }
                } else if all_variants.iter().any(|v| v == name) {
                    covered.insert(name.clone());
                }
            }
            Pattern::Ident(id) => {
                if all_variants.iter().any(|v| v == id) {
                    covered.insert(id.clone());
                } else {
                    has_catch_all = true;
                }
            }
            _ => {}
        }
    }

    if has_catch_all {
        return;
    }

    let missing: Vec<&str> = all_variants
        .iter()
        .filter(|v| !covered.contains(v.as_str()))
        .map(String::as_str)
        .collect();

    if !missing.is_empty() {
        let missing_list = missing
            .iter()
            .map(|v| format!("{enum_name}.{v}"))
            .collect::<Vec<_>>()
            .join(", ");
        diags.push(
            DiagnosticEnvelope::error(
                "E_TYPE_NON_EXHAUSTIVE_MATCH",
                OvenVerdict::Raw,
                stmt_span,
                format!(
                    "non-exhaustive match on enum '{enum_name}': missing arm(s) for {missing_list}"
                ),
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair(format!(
                "Add match arm(s) for {missing_list} or add a catch-all `_ => ...` arm."
            )),
        );
    }
}

// ===========================================================================
// 12. Refine Target Symbol & Threshold Sanity Validation
// ===========================================================================

fn eval_small_int_expr(e: &Expr) -> Option<i64> {
    match e {
        Expr::Int(n) => Some(*n as i64),
        Expr::Unary { op: UnaryOp::Neg, expr } => eval_small_int_expr(&expr.node).map(|v| -v),
        _ => None,
    }
}

fn parse_refine_kv_pairs(text: &str, out: &mut BTreeMap<String, String>) {
    for part in text.split(',') {
        let trimmed = part.trim();
        if let Some((k, v)) = trimmed.split_once('=') {
            let key = k.trim();
            let val = v.trim();
            if !key.is_empty() && !val.is_empty() {
                out.insert(key.to_string(), val.to_string());
            }
        }
    }
}

fn parse_signed_i64(s: &str) -> Option<i64> {
    let cleaned = s.trim().replace('_', "");
    cleaned.parse::<i64>().ok()
}

fn check_refine_threshold_stmts(
    target: &str,
    stmts: &[Spanned<Stmt>],
    default_n: Option<i64>,
    fallback_span: Span,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut kv: BTreeMap<String, String> = BTreeMap::new();
    let mut kv_spans: BTreeMap<String, Span> = BTreeMap::new();

    for s in stmts {
        let Stmt::Assign { pattern: Pattern::Ident(key), value, .. } = &s.node else {
            continue;
        };
        match key.as_str() {
            "profile" | "params" => {
                if let Expr::Map(entries) = &value.node {
                    for (ek, ev) in entries {
                        let k = match &ek.node {
                            Expr::Str(t) => t.clone(),
                            other => format_expr(other),
                        };
                        let v = match &ev.node {
                            Expr::Str(t) => t.clone(),
                            Expr::Int(n) => n.to_string(),
                            other => format_expr(other),
                        };
                        kv_spans.insert(k.clone(), ek.span);
                        kv.insert(k, v);
                    }
                } else {
                    let text = match &value.node {
                        Expr::Str(t) => t.clone(),
                        other => format_expr(other),
                    };
                    let mut local = BTreeMap::new();
                    parse_refine_kv_pairs(&text, &mut local);
                    for (k, v) in local {
                        kv_spans.insert(k.clone(), s.span);
                        kv.insert(k, v);
                    }
                }
            }
            "target" | "estimators" => {}
            other => {
                let val_str = match &value.node {
                    Expr::Str(t) => t.clone(),
                    _ => {
                        if let Some(n) = eval_small_int_expr(&value.node) {
                            n.to_string()
                        } else {
                            format_expr(&value.node)
                        }
                    }
                };
                kv_spans.insert(other.to_string(), s.span);
                kv.insert(other.to_string(), val_str);
            }
        }
    }

    // Lattice parameter blocks use `q` (and sometimes `t` for plaintext modulus in BFV/BGV),
    // so treat bare `t` as a threshold only when lattice modulus `q` is not set.
    let is_lattice_block = kv.contains_key("q") || kv.contains_key("eta") || kv.contains_key("sigma");
    let thresh_key = if kv.contains_key("threshold") {
        Some("threshold")
    } else if !is_lattice_block && kv.contains_key("t") {
        Some("t")
    } else {
        None
    };

    let Some(tk) = thresh_key else {
        return;
    };
    let Some(t_val) = kv.get(tk).and_then(|v| parse_signed_i64(v)) else {
        return;
    };
    let span = kv_spans.get(tk).copied().unwrap_or(fallback_span);

    let n_val = ["n", "parties", "signers", "total"]
        .iter()
        .find_map(|k| kv.get(*k).and_then(|v| parse_signed_i64(v)))
        .or(default_n);

    if t_val < 1 {
        diags.push(
            DiagnosticEnvelope::error(
                "E_REFINE_INVALID_THRESHOLD",
                OvenVerdict::Underbaked,
                span,
                format!(
                    "refine '{target}' has invalid threshold {tk} = {t_val}: threshold must be at least 1"
                ),
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair("Set threshold `t` (or `threshold`) to an integer satisfying `1 <= t <= n`."),
        );
    } else if let Some(n) = n_val {
        if n < 1 || t_val > n {
            diags.push(
                DiagnosticEnvelope::error(
                    "E_REFINE_INVALID_THRESHOLD",
                    OvenVerdict::Underbaked,
                    span,
                    format!(
                        "refine '{target}' has invalid threshold {tk} = {t_val} for n = {n}: requires 1 <= {tk} <= n"
                    ),
                )
                .with_cause(BurnCause::SyntaxOrTypeError)
                .with_repair(format!(
                    "Ensure threshold satisfies `1 <= {tk} <= n` (e.g. lower `{tk}` to at most {n} or increase `n` to at least {t_val})."
                )),
            );
        }
    }
}

fn check_proof_aliases_and_simulators(
    decls: &[&Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut simulators: BTreeSet<String> = BTreeSet::new();
    for decl in decls {
        if let TopDecl::Simulator { name, .. } = &decl.node {
            simulators.insert(name.clone());
        }
    }
    fn check_strategy(
        strat: &HopStrategy,
        span: Span,
        simulators: &BTreeSet<String>,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        if strat.kind == "rewrite" {
            diags.push(
                DiagnosticEnvelope::warning(
                    "W_DEPRECATED_ATTR",
                    span,
                    "proof tactic alias `rewrite` is deprecated; use canonical `egg`",
                )
                .with_repair("Replace `by rewrite` with `by egg`."),
            );
        }
        for arg in &strat.args {
            let raw_arg = match &arg.node {
                Expr::Ident(id) => id.clone(),
                other => format_expr(other),
            };
            if matches!(raw_arg.as_str(), "auto" | "game_equiv" | "game_lower") {
                diags.push(
                    DiagnosticEnvelope::warning(
                        "W_DEPRECATED_ATTR",
                        arg.span,
                        format!(
                            "proof tactic argument alias `{raw_arg}` is deprecated; use canonical `canonicalize` instead"
                        ),
                    )
                    .with_repair(
                        "Use `by canonicalize` instead of passing the legacy alias argument.",
                    ),
                );
            }
        }
        let _ = simulators;
    }
    fn walk(
        items: &[Spanned<ProofItem>],
        simulators: &BTreeSet<String>,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        for item in items {
            match &item.node {
                ProofItem::Case {
                    kind,
                    parties,
                    using,
                    body,
                } => {
                    let label = format!("{}({})", kind, parties.join(", "));
                    if let Some(sim_expr) = using {
                        let sim_txt = match &sim_expr.node {
                            Expr::Ident(id) => id.clone(),
                            Expr::Call { callee, .. } => match &callee.node {
                                Expr::Ident(id) => id.clone(),
                                other => format_expr(other),
                            },
                            other => format_expr(other),
                        };
                        let sim_base = sim_txt.split('(').next().unwrap_or(&sim_txt).trim();
                        if !simulators.contains(sim_base) {
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_NAME_UNDEFINED",
                                    OvenVerdict::Underbaked,
                                    sim_expr.span,
                                    format!(
                                        "case '{label}' uses undeclared simulator '{sim_base}'"
                                    ),
                                )
                                .with_cause(BurnCause::CapabilityGap)
                                .with_repair(format!(
                                    "Declare `simulator {sim_base} for ... realizing ...:` in scope, or use a declared simulator."
                                )),
                            );
                        }
                    }
                    walk(body, simulators, diags);
                }
                ProofItem::HopChain { hops, .. } => {
                    for step in hops {
                        let valid_target =
                            crate::protocol_check::is_valid_decl_ref_expr(&step.target.node)
                                || matches!(&step.target.node, Expr::Index { .. });
                        if !valid_target {
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_TYPE_MISMATCH",
                                    OvenVerdict::Raw,
                                    step.target.span,
                                    format!(
                                        "hop arrow `~>` target must be a game identifier or expression, got `{}`",
                                        format_expr(&step.target.node)
                                    ),
                                )
                                .with_cause(BurnCause::SyntaxOrTypeError)
                                .with_repair(
                                    "Specify a declared game identifier or parameterized game call after `~>` (e.g. `G0 ~> G1 by eq`).",
                                ),
                            );
                        }
                        check_strategy(&step.strategy, step.target.span, simulators, diags);
                    }
                }
                ProofItem::ByStrategy(strat) => {
                    check_strategy(strat, item.span, simulators, diags);
                }
                ProofItem::Game { .. } | ProofItem::CheckBound { .. } | ProofItem::Stmt(_) => {}
            }
        }
    }
    for decl in decls {
        match &decl.node {
            TopDecl::Theorem { proof, .. } | TopDecl::Lemma { proof, .. } => {
                walk(proof, &simulators, diags);
            }
            _ => {}
        }
    }
}

fn check_refine_targets_and_thresholds(
    items: &[Spanned<TopDecl>],
    all_decls: &[&Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut known_targets: BTreeSet<String> = BTreeSet::new();
    let mut default_n: Option<i64> = None;

    for decl in all_decls {
        match &decl.node {
            TopDecl::Theorem { name, .. }
            | TopDecl::Lemma { name, .. }
            | TopDecl::Protocol { name, .. }
            | TopDecl::Functionality { name, .. }
            | TopDecl::Scheme { name, .. }
            | TopDecl::Game { name, .. }
            | TopDecl::Simulator { name, .. } => {
                known_targets.insert(name.clone());
            }
            TopDecl::Module { name, params, .. } => {
                known_targets.insert(name.clone());
                for p in params {
                    if matches!(p.name.as_str(), "n" | "parties" | "signers" | "total") {
                        if let Some(def) = &p.default {
                            if let Some(val) = eval_small_int_expr(&def.node) {
                                default_n = Some(val);
                            }
                        }
                    }
                }
            }
            TopDecl::Import(items) => {
                for it in items {
                    if let Some(alias) = &it.alias {
                        known_targets.insert(alias.clone());
                    } else if !it.group.is_empty() {
                        for g in &it.group {
                            known_targets.insert(g.clone());
                        }
                    } else if let Some(last) = it.path.last() {
                        known_targets.insert(last.clone());
                    }
                }
            }
            _ => {}
        }
    }

    check_refine_targets_in_scope(items, &known_targets, default_n, diags);
}

fn check_refine_targets_in_scope(
    items: &[Spanned<TopDecl>],
    known_targets: &BTreeSet<String>,
    default_n: Option<i64>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    // Kimi:RT-5-13: duplicate-refine tracking is scoped per module/block so distinct
    // module-local theorems `M1.t` and `M2.t` can each have `refine t:`.
    let mut seen_refine_targets: BTreeMap<String, Span> = BTreeMap::new();
    for decl in items {
        match &decl.node {
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Algebra { body, .. } => {
                check_refine_targets_in_scope(body, known_targets, default_n, diags);
            }
            TopDecl::Refine { target, body } => {
                if let Some(prev_span) = seen_refine_targets.get(target) {
                    let mut d = DiagnosticEnvelope::error(
                        "E_DUPLICATE_DECL",
                        OvenVerdict::Raw,
                        decl.span,
                        format!("duplicate refine block for target '{target}'"),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!(
                        "Merge the two `refine {target}:` blocks into one or remove the duplicate."
                    ));
                    d.secondary_spans
                        .push((*prev_span, format!("first refine block for '{target}'")));
                    diags.push(d);
                } else {
                    seen_refine_targets.insert(target.clone(), decl.span);
                }
                let resolved = known_targets.contains(target)
                    || target
                        .rsplit_once('.')
                        .is_some_and(|(_, suffix)| known_targets.contains(suffix));
                if !resolved {
                    let suggestion = if known_targets.is_empty() {
                        "Declare a matching `theorem`, `lemma`, `protocol`, or `scheme` before refining it."
                            .to_string()
                    } else {
                        let sample: Vec<&str> =
                            known_targets.iter().take(6).map(String::as_str).collect();
                        format!(
                            "Check spelling of '{target}'; declared target symbols in scope include: {}.",
                            sample.join(", ")
                        )
                    };
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_REFINE_UNKNOWN_TARGET",
                            OvenVerdict::Underbaked,
                            decl.span,
                            format!(
                                "refine block targets unknown symbol '{target}' (no matching theorem, lemma, protocol, scheme, or module in scope)"
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(suggestion),
                    );
                }
                check_refine_threshold_stmts(target, body, default_n, decl.span, diags);
            }
            TopDecl::Theorem { name, refine, .. } if !refine.is_empty() => {
                check_refine_threshold_stmts(name, refine, default_n, decl.span, diags);
            }
            _ => {}
        }
    }
}

// ===========================================================================
// 13. Cross-Party Private Variable Scoping & Wire Tuple Arity Checking
// ===========================================================================

struct CrossPartyState {
    protocol_name: String,
    global_names: BTreeSet<String>,
    shared_vars: BTreeSet<String>,
    /// Variables visible to each party (bound locally by that party or received over a wire).
    party_visible: BTreeMap<String, BTreeSet<String>>,
    /// Canonical wire expressions received by each party (e.g. `g ^ a` from `L -> S: g^a`),
    /// allowing the receiver to reference the exact transmitted expression without exposing `a`.
    party_visible_exprs: BTreeMap<String, BTreeSet<String>>,
    /// Variables bound inside a party block (maps var -> (owner_party, def_span)).
    party_private_defs: BTreeMap<String, (String, Span)>,
    /// Tuple arity of variables bound to tuple literals within each party.
    party_tuple_arities: BTreeMap<(String, String), usize>,
    /// Last wire tuple arity sent on a directed edge `(from, to)`.
    last_wire_arity: BTreeMap<(String, String), (usize, Span)>,
    /// Last wire tuple arity sent to receiver `to` from any sender.
    last_wire_to: BTreeMap<String, (String, usize, Span)>,
    /// Deduplicate cross-party read diagnostics per (reader_party, var).
    reported_reads: BTreeSet<(String, String)>,
}

fn collect_transmitted_expr_forms(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_transmitted_expr_forms(&x.node, out);
            }
        }
        Expr::Ident(_) => {}
        other => {
            out.insert(format_expr(other));
        }
    }
}

fn check_party_expr_reads(
    party: &str,
    expr: &Expr,
    span: Span,
    state: &mut CrossPartyState,
    lexical_shadow: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    // If this entire sub-expression was transmitted verbatim to `party` (e.g. `L -> S: g^a`),
    // allow referencing that wire value without exposing its internal secret components.
    if !matches!(expr, Expr::Ident(_)) {
        if let Some(exprs) = state.party_visible_exprs.get(party) {
            if !exprs.is_empty() && exprs.contains(&format_expr(expr)) {
                return;
            }
        }
    }
    match expr {
        Expr::Ident(name) => {
            state.check_party_read(party, name, span, lexical_shadow, diags);
        }
        Expr::Call { callee, using, args } => {
            check_party_expr_reads(party, &callee.node, callee.span, state, lexical_shadow, diags);
            for (_, e) in using {
                check_party_expr_reads(party, &e.node, e.span, state, lexical_shadow, diags);
            }
            for a in args {
                check_party_expr_reads(party, &a.value.node, a.value.span, state, lexical_shadow, diags);
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            check_party_expr_reads(party, &lhs.node, lhs.span, state, lexical_shadow, diags);
            check_party_expr_reads(party, &rhs.node, rhs.span, state, lexical_shadow, diags);
        }
        Expr::Unary { expr: inner, .. }
        | Expr::InlineSample(inner)
        | Expr::Card(inner)
        | Expr::Prob(inner) => {
            check_party_expr_reads(party, &inner.node, inner.span, state, lexical_shadow, diags);
        }
        Expr::Field { base, .. } => {
            check_party_expr_reads(party, &base.node, base.span, state, lexical_shadow, diags);
        }
        Expr::Index { base, index } => {
            check_party_expr_reads(party, &base.node, base.span, state, lexical_shadow, diags);
            check_party_expr_reads(party, &index.node, index.span, state, lexical_shadow, diags);
        }
        Expr::Slice { base, start, end } => {
            check_party_expr_reads(party, &base.node, base.span, state, lexical_shadow, diags);
            if let Some(s) = start {
                check_party_expr_reads(party, &s.node, s.span, state, lexical_shadow, diags);
            }
            if let Some(e) = end {
                check_party_expr_reads(party, &e.node, e.span, state, lexical_shadow, diags);
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                check_party_expr_reads(party, &x.node, x.span, state, lexical_shadow, diags);
            }
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                check_party_expr_reads(party, &k.node, k.span, state, lexical_shadow, diags);
                check_party_expr_reads(party, &v.node, v.span, state, lexical_shadow, diags);
            }
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            check_party_expr_reads(party, &cond.node, cond.span, state, lexical_shadow, diags);
            check_party_expr_reads(party, &then_expr.node, then_expr.span, state, lexical_shadow, diags);
            check_party_expr_reads(party, &else_expr.node, else_expr.span, state, lexical_shadow, diags);
        }
        Expr::Range { start, end, .. } => {
            check_party_expr_reads(party, &start.node, start.span, state, lexical_shadow, diags);
            check_party_expr_reads(party, &end.node, end.span, state, lexical_shadow, diags);
        }
        Expr::ListComp { elem, var, iter, filter }
        | Expr::SetComp { elem, var, iter, filter } => {
            check_party_expr_reads(party, &iter.node, iter.span, state, lexical_shadow, diags);
            let mut inner_shadow = lexical_shadow.clone();
            let mut bound = Vec::new();
            collect_pattern_idents(var, &mut bound);
            inner_shadow.extend(bound);
            check_party_expr_reads(party, &elem.node, elem.span, state, &inner_shadow, diags);
            if let Some(f) = filter {
                check_party_expr_reads(party, &f.node, f.span, state, &inner_shadow, diags);
            }
        }
        Expr::Lambda { params, body } => {
            let mut inner_shadow = lexical_shadow.clone();
            for p in params {
                inner_shadow.insert(p.name.clone());
            }
            match body {
                LambdaBody::Expr(e) => {
                    check_party_expr_reads(party, &e.node, e.span, state, &inner_shadow, diags);
                }
                LambdaBody::Block(stmts) => {
                    check_cross_party_stmts(party, stmts, state, &mut inner_shadow, diags);
                }
            }
        }
        _ => {}
    }
}

impl CrossPartyState {
    fn record_party_def(&mut self, party: &str, var: String, span: Span) {
        self.party_visible
            .entry(party.to_string())
            .or_default()
            .insert(var.clone());
        if !self.shared_vars.contains(&var) {
            self.party_private_defs
                .entry(var)
                .or_insert_with(|| (party.to_string(), span));
        }
    }

    fn check_party_read(
        &mut self,
        party: &str,
        var: &str,
        span: Span,
        lexical_shadow: &BTreeSet<String>,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        if lexical_shadow.contains(var)
            || self.global_names.contains(var)
            || self.shared_vars.contains(var)
        {
            return;
        }
        if self
            .party_visible
            .get(party)
            .is_some_and(|set| set.contains(var))
        {
            return;
        }
        if let Some((owner, _)) = self.party_private_defs.get(var) {
            if owner != party
                && self
                    .reported_reads
                    .insert((party.to_string(), var.to_string()))
            {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_CROSS_PARTY_READ",
                        OvenVerdict::Raw,
                        span,
                        format!(
                            "protocol '{}': party '{}' reads variable '{}' which is private to party '{}' and was never transmitted to '{}'",
                            self.protocol_name, party, var, owner, party
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!(
                        "Transmit '{var}' explicitly with `{owner} -> {party}: {var}` (or move shared setup such as pre-shared keys out of `{owner}:` into protocol-level setup/state)."
                    )),
                );
            }
        }
    }
}

fn collect_transmitted_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(id) => {
            out.insert(id.clone());
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_transmitted_idents(&x.node, out);
            }
        }
        Expr::Map(entries) => {
            for (_, v) in entries {
                collect_transmitted_idents(&v.node, out);
            }
        }
        Expr::Index { base, .. } => {
            if let Expr::Ident(id) = &base.node {
                out.insert(id.clone());
            }
        }
        Expr::Field { base, .. } => {
            if let Expr::Ident(id) = &base.node {
                out.insert(id.clone());
            }
        }
        Expr::Call { callee, args, .. } => {
            // Message wrapper / constructor tags like `Msg(a, b)` or `Cipher(c)` propagate their
            // direct arguments, whereas cryptographic functions (H, Enc, Sign, etc.) do NOT
            // expose their secret inputs.
            if let Expr::Ident(name) = &callee.node {
                let is_msg_ctor = name.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                    && !matches!(
                        name.as_str(),
                        "H" | "Hash"
                            | "SHA256"
                            | "SHA3"
                            | "SHA3_256"
                            | "BLAKE3"
                            | "Poseidon2"
                            | "PRF"
                            | "MAC"
                            | "HMAC"
                            | "Enc"
                            | "AEAD"
                            | "Sign"
                            | "Commit"
                            | "Prove"
                            | "ZKP"
                            | "Encaps"
                            | "HashToCurve"
                    );
                if is_msg_ctor {
                    for a in args {
                        collect_transmitted_idents(&a.value.node, out);
                    }
                }
            }
        }
        _ => {}
    }
}

fn expr_wire_arity(
    expr: &Expr,
    sender: &str,
    tuple_arities: &BTreeMap<(String, String), usize>,
) -> usize {
    match expr {
        Expr::Tuple(xs) => xs.len(),
        Expr::Ident(id) => tuple_arities
            .get(&(sender.to_string(), id.clone()))
            .copied()
            .unwrap_or(1),
        _ => 1,
    }
}

fn check_cross_party_and_wire_arity(
    decls: &[&Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut global_names: BTreeSet<String> = BTreeSet::new();
    for decl in decls {
        match &decl.node {
            TopDecl::Const { name, .. }
            | TopDecl::Fn { name, .. }
            | TopDecl::Algebra { name, .. }
            | TopDecl::Struct { name, .. }
            | TopDecl::Enum { name, .. }
            | TopDecl::Protocol { name, .. }
            | TopDecl::Functionality { name, .. }
            | TopDecl::Oracle { name, .. }
            | TopDecl::Stub { name, .. }
            | TopDecl::Scheme { name, .. }
            | TopDecl::Assumption { name, .. }
            | TopDecl::TypeAlias { name, .. }
            | TopDecl::SBox { name, .. }
            | TopDecl::Game { name, .. }
            | TopDecl::Simulator { name, .. }
            | TopDecl::Reduction { name, .. } => {
                global_names.insert(name.clone());
            }
            TopDecl::Module { name, params, .. } => {
                global_names.insert(name.clone());
                for p in params {
                    global_names.insert(p.name.clone());
                }
            }
            TopDecl::Import(items) => {
                for it in items {
                    if let Some(alias) = &it.alias {
                        global_names.insert(alias.clone());
                    } else if !it.group.is_empty() {
                        for g in &it.group {
                            global_names.insert(g.clone());
                        }
                    } else if let Some(last) = it.path.last() {
                        global_names.insert(last.clone());
                    }
                }
            }
            TopDecl::Stmt(Stmt::Assign { pattern, .. } | Stmt::Sample { pattern, .. }) => {
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                global_names.extend(bound);
            }
            _ => {}
        }
    }

    for decl in decls {
        let TopDecl::Protocol { name, params, parties, body, .. } = &decl.node else {
            continue;
        };
        let mut shared_vars: BTreeSet<String> = BTreeSet::new();
        for p in params {
            shared_vars.insert(p.name.clone());
        }
        for p in parties {
            shared_vars.insert(p.clone());
        }
        // Pre-collect protocol-level `state:` fields so they are visible across all rounds.
        collect_proto_state_fields(body, &mut shared_vars);

        let mut state = CrossPartyState {
            protocol_name: name.clone(),
            global_names: global_names.clone(),
            shared_vars,
            party_visible: BTreeMap::new(),
            party_visible_exprs: BTreeMap::new(),
            party_private_defs: BTreeMap::new(),
            party_tuple_arities: BTreeMap::new(),
            last_wire_arity: BTreeMap::new(),
            last_wire_to: BTreeMap::new(),
            reported_reads: BTreeSet::new(),
        };

        check_cross_party_proto_stmts(body, &mut state, diags);
    }
}

fn collect_proto_state_fields(stmts: &[Spanned<ProtoStmt>], shared: &mut BTreeSet<String>) {
    for item in stmts {
        match &item.node {
            ProtoStmt::State(fields) => {
                for (name, _) in fields {
                    shared.insert(name.clone());
                }
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                collect_proto_state_fields(body, shared);
            }
            _ => {}
        }
    }
}

fn check_cross_party_proto_stmts(
    stmts: &[Spanned<ProtoStmt>],
    state: &mut CrossPartyState,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for item in stmts {
        match &item.node {
            ProtoStmt::State(fields) => {
                for (name, _) in fields {
                    state.shared_vars.insert(name.clone());
                }
            }
            ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                check_cross_party_proto_stmts(body, state, diags);
            }
            ProtoStmt::LoopRound { var, body, .. } => {
                state.shared_vars.insert(var.clone());
                check_cross_party_proto_stmts(body, state, diags);
            }
            ProtoStmt::PartyBlock { party, body } => {
                let mut lexical = BTreeSet::new();
                check_cross_party_stmts(party, body, state, &mut lexical, diags);
            }
            ProtoStmt::SendArrow { from, to, msg } => {
                // Sender reads `msg` in its own visibility scope.
                let lexical = BTreeSet::new();
                check_party_expr_reads(from, &msg.node, msg.span, state, &lexical, diags);
                // Propagate directly transmitted identifiers and canonical wire expressions to `to`.
                let mut tx_idents = BTreeSet::new();
                collect_transmitted_idents(&msg.node, &mut tx_idents);
                let to_vis = state.party_visible.entry(to.clone()).or_default();
                for id in tx_idents {
                    to_vis.insert(id);
                }
                let mut tx_exprs = BTreeSet::new();
                collect_transmitted_expr_forms(&msg.node, &mut tx_exprs);
                if !tx_exprs.is_empty() {
                    state
                        .party_visible_exprs
                        .entry(to.clone())
                        .or_default()
                        .extend(tx_exprs);
                }
                // Record wire tuple arity for `(from, to)`.
                let arity = expr_wire_arity(&msg.node, from, &state.party_tuple_arities);
                state
                    .last_wire_arity
                    .insert((from.clone(), to.clone()), (arity, msg.span));
                state
                    .last_wire_to
                    .insert(to.clone(), (from.clone(), arity, msg.span));
            }
            ProtoStmt::OnHandler { .. } => {
                // Reactive handlers have their own event scope.
            }
            ProtoStmt::Stmt(s) => {
                // Protocol-level statement outside any PartyBlock defines shared setup bindings.
                match s {
                    Stmt::Assign { pattern, .. }
                    | Stmt::Sample { pattern, .. }
                    | Stmt::Recv { pattern, .. } => {
                        let mut bound = Vec::new();
                        collect_pattern_idents(pattern, &mut bound);
                        for v in bound {
                            state.shared_vars.insert(v);
                        }
                    }
                    _ => {}
                }
            }
        }
    }
}

fn check_cross_party_stmts(
    party: &str,
    stmts: &[Spanned<Stmt>],
    state: &mut CrossPartyState,
    lexical_shadow: &mut BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, value, .. } => {
                check_party_expr_reads(party, &value.node, value.span, state, lexical_shadow, diags);
                if let Pattern::Ident(name) = pattern {
                    if let Expr::Tuple(xs) = &value.node {
                        state
                            .party_tuple_arities
                            .insert((party.to_string(), name.clone()), xs.len());
                    } else {
                        state
                            .party_tuple_arities
                            .remove(&(party.to_string(), name.clone()));
                    }
                }
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for v in bound {
                    state.record_party_def(party, v, s.span);
                }
            }
            Stmt::Sample { pattern, dist } => {
                check_party_expr_reads(party, &dist.node, dist.span, state, lexical_shadow, diags);
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for v in bound {
                    state.record_party_def(party, v, s.span);
                }
            }
            Stmt::Recv { pattern, source, from_recv } => {
                if !from_recv {
                    check_party_expr_reads(
                        party,
                        &source.node,
                        source.span,
                        state,
                        lexical_shadow,
                        diags,
                    );
                } else {
                    // Explicit `recv`: validate tuple destructuring arity against the last wire send.
                    let recv_arity = match pattern {
                        Pattern::Tuple(pats) => pats.len(),
                        _ => 1,
                    };
                    if recv_arity > 1 {
                        let sender_name = match &source.node {
                            Expr::Ident(id) => Some(id.as_str()),
                            Expr::Str(s) => Some(s.as_str()),
                            _ => None,
                        };
                        let matched_wire = sender_name
                            .and_then(|src| {
                                state
                                    .last_wire_arity
                                    .get(&(src.to_string(), party.to_string()))
                                    .map(|(arity, sp)| (src.to_string(), *arity, *sp))
                            })
                            .or_else(|| state.last_wire_to.get(party).cloned());
                        if let Some((from_party, sent_arity, _)) = matched_wire {
                            if sent_arity != recv_arity {
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_TYPE_WIRE_ARITY_MISMATCH",
                                        OvenVerdict::Raw,
                                        s.span,
                                        format!(
                                            "protocol '{}': party '{}' destructures {recv_arity} tuple elements on `recv`, but '{}' sent {sent_arity} element(s)",
                                            state.protocol_name, party, from_party
                                        ),
                                    )
                                    .with_cause(BurnCause::SyntaxOrTypeError)
                                    .with_repair(format!(
                                        "Match the `recv` tuple pattern in '{party}' to the {sent_arity}-element wire message sent by '{from_party}'."
                                    )),
                                );
                            }
                        }
                    }
                }
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for v in bound {
                    state.record_party_def(party, v, s.span);
                }
            }
            Stmt::Send { msg, to } => {
                check_party_expr_reads(party, &msg.node, msg.span, state, lexical_shadow, diags);
                let mut tx_idents = BTreeSet::new();
                collect_transmitted_idents(&msg.node, &mut tx_idents);
                let to_vis = state.party_visible.entry(to.clone()).or_default();
                for id in tx_idents {
                    to_vis.insert(id);
                }
                let mut tx_exprs = BTreeSet::new();
                collect_transmitted_expr_forms(&msg.node, &mut tx_exprs);
                if !tx_exprs.is_empty() {
                    state
                        .party_visible_exprs
                        .entry(to.clone())
                        .or_default()
                        .extend(tx_exprs);
                }
                let arity = expr_wire_arity(&msg.node, party, &state.party_tuple_arities);
                state
                    .last_wire_arity
                    .insert((party.to_string(), to.clone()), (arity, msg.span));
                state
                    .last_wire_to
                    .insert(to.clone(), (party.to_string(), arity, msg.span));
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                check_party_expr_reads(party, &cond.node, cond.span, state, lexical_shadow, diags);
            }
            Stmt::Deliver { msg, .. }
            | Stmt::Output(msg)
            | Stmt::Yield(msg)
            | Stmt::Expr(msg) => {
                check_party_expr_reads(party, &msg.node, msg.span, state, lexical_shadow, diags);
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                check_party_expr_reads(party, &e.node, e.span, state, lexical_shadow, diags);
            }
            Stmt::Print(es) | Stmt::Log(es) => {
                for e in es {
                    check_party_expr_reads(party, &e.node, e.span, state, lexical_shadow, diags);
                }
            }
            Stmt::If { cond, then_branch, else_branch } => {
                check_party_expr_reads(party, &cond.node, cond.span, state, lexical_shadow, diags);
                let mut then_lex = lexical_shadow.clone();
                check_cross_party_stmts(party, then_branch, state, &mut then_lex, diags);
                if let Some(eb) = else_branch {
                    let mut else_lex = lexical_shadow.clone();
                    check_cross_party_stmts(party, eb, state, &mut else_lex, diags);
                }
            }
            Stmt::Match { scrutinee, arms } => {
                check_party_expr_reads(
                    party,
                    &scrutinee.node,
                    scrutinee.span,
                    state,
                    lexical_shadow,
                    diags,
                );
                for (pat, body) in arms {
                    let mut arm_lex = lexical_shadow.clone();
                    let mut bound = Vec::new();
                    collect_pattern_idents(pat, &mut bound);
                    arm_lex.extend(bound);
                    check_cross_party_stmts(party, body, state, &mut arm_lex, diags);
                }
            }
            Stmt::For { var, iter, body } => {
                check_party_expr_reads(party, &iter.node, iter.span, state, lexical_shadow, diags);
                let mut loop_lex = lexical_shadow.clone();
                let mut bound = Vec::new();
                collect_pattern_idents(var, &mut bound);
                loop_lex.extend(bound);
                check_cross_party_stmts(party, body, state, &mut loop_lex, diags);
            }
            Stmt::While { cond, body, .. } => {
                check_party_expr_reads(party, &cond.node, cond.span, state, lexical_shadow, diags);
                let mut loop_lex = lexical_shadow.clone();
                check_cross_party_stmts(party, body, state, &mut loop_lex, diags);
            }
            Stmt::Loop { body } => {
                let mut loop_lex = lexical_shadow.clone();
                check_cross_party_stmts(party, body, state, &mut loop_lex, diags);
            }
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------------
// 15. Termination `decreases` Measure Validation (DCL-22)
//     - E_LEAN_TERMINATION_UNPROVED
// ---------------------------------------------------------------------------

struct RecursiveCallSite {
    callee_idx: usize,
    span: Span,
    resolved_args: Vec<(Option<String>, Expr)>,
    nonneg_vars: BTreeSet<String>,
    nonneg_diffs: BTreeSet<(String, String)>,
}

#[derive(Clone, Default)]
struct NonnegCtx {
    vars: BTreeSet<String>,
    diffs: BTreeSet<(String, String)>,
}

impl NonnegCtx {
    fn invalidate(&mut self, name: &str) {
        self.vars.remove(name);
        self.diffs.retain(|(a, b)| a != name && b != name);
    }

    fn record_ge(&mut self, hi: &Expr, lo: &Expr, strict: bool) {
        if let Expr::Ident(x) = hi {
            if let Some(k) = eval_const_i128(lo) {
                if (strict && k >= -1) || (!strict && k >= 0) {
                    self.vars.insert(x.clone());
                }
            } else if let Expr::Ident(y) = lo {
                self.diffs.insert((x.clone(), y.clone()));
            }
        }
    }

    fn extract_cond(&mut self, cond: &Expr, negated: bool) {
        match cond {
            Expr::Unary {
                op: UnaryOp::Not,
                expr,
            } => self.extract_cond(&expr.node, !negated),
            Expr::Binary {
                op: BinOp::And,
                lhs,
                rhs,
            } if !negated => {
                self.extract_cond(&lhs.node, false);
                self.extract_cond(&rhs.node, false);
            }
            Expr::Binary {
                op: BinOp::Or,
                lhs,
                rhs,
            } if negated => {
                self.extract_cond(&lhs.node, true);
                self.extract_cond(&rhs.node, true);
            }
            Expr::Binary { op, lhs, rhs } => match (op, negated) {
                (BinOp::Ge, false) | (BinOp::Lt, true) => self.record_ge(&lhs.node, &rhs.node, false),
                (BinOp::Gt, false) | (BinOp::Le, true) => self.record_ge(&lhs.node, &rhs.node, true),
                (BinOp::Le, false) | (BinOp::Gt, true) => self.record_ge(&rhs.node, &lhs.node, false),
                (BinOp::Lt, false) | (BinOp::Ge, true) => self.record_ge(&rhs.node, &lhs.node, true),
                _ => {}
            },
            _ => {}
        }
    }
}

struct DecFnDeclRef<'a> {
    name: &'a str,
    params: &'a [Param],
    decreases: Option<&'a Spanned<Expr>>,
    body: &'a [Spanned<Stmt>],
    span: Span,
}

fn check_decreases_measures(
    ir: &TypedIr,
    all_decls: &[&Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let aliases = TypeAliasTable::from_decls(all_decls);
    check_decreases_in_scope(ir.level, &ir.ast.items, &aliases, diags);
}

fn check_decreases_in_scope(
    level: Level,
    items: &[Spanned<TopDecl>],
    aliases: &TypeAliasTable,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    // Recurse into nested scopes so SCCs stay scoped per module/scheme/algebra/reduction.
    let mut scope_fns: Vec<DecFnDeclRef<'_>> = Vec::new();
    for item in items {
        match &item.node {
            TopDecl::Fn {
                name,
                params,
                decreases,
                body,
                ..
            } => {
                scope_fns.push(DecFnDeclRef {
                    name: name.as_str(),
                    params,
                    decreases: decreases.as_ref(),
                    body,
                    span: item.span,
                });
            }
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Algebra { body, .. } => {
                check_decreases_in_scope(level, body, aliases, diags);
            }
            TopDecl::Reduction { methods, .. } if !methods.is_empty() => {
                check_decreases_in_scope(level, methods, aliases, diags);
            }
            _ => {}
        }
    }

    if scope_fns.is_empty() {
        return;
    }

    let mut fn_idx_by_name: BTreeMap<&str, usize> = BTreeMap::new();
    for (idx, f) in scope_fns.iter().enumerate() {
        fn_idx_by_name.entry(f.name).or_insert(idx);
    }

    let mut all_calls: Vec<Vec<RecursiveCallSite>> = Vec::with_capacity(scope_fns.len());
    let mut adj: Vec<Vec<usize>> = Vec::with_capacity(scope_fns.len());
    for f in &scope_fns {
        let mut local_defs: BTreeMap<String, Expr> = BTreeMap::new();
        let mut nonneg_ctx = NonnegCtx::default();
        let mut calls: Vec<RecursiveCallSite> = Vec::new();
        collect_scope_calls(
            &fn_idx_by_name,
            f.body,
            &mut local_defs,
            &mut nonneg_ctx,
            &mut calls,
        );
        let mut targets: BTreeSet<usize> = BTreeSet::new();
        for c in &calls {
            targets.insert(c.callee_idx);
        }
        adj.push(targets.into_iter().collect());
        all_calls.push(calls);
    }

    // DS:EXT-GW5-184: compute call-graph SCCs so mutually recursive functions at L3
    // also require a valid decreasing measure.
    let sccs = compute_call_sccs(&adj);
    let mut scc_of: Vec<usize> = vec![0; scope_fns.len()];
    for (scc_id, members) in sccs.iter().enumerate() {
        for &m in members {
            scc_of[m] = scc_id;
        }
    }

    for (u, f) in scope_fns.iter().enumerate() {
        let param_names: Vec<&str> = f.params.iter().map(|p| p.name.as_str()).collect();
        let param_set: BTreeSet<&str> = param_names.iter().copied().collect();
        let param_map: BTreeMap<&str, &Param> =
            f.params.iter().map(|p| (p.name.as_str(), p)).collect();

        let scc_members = &sccs[scc_of[u]];
        let has_self_edge = adj[u].contains(&u);
        let is_recursive = scc_members.len() > 1 || has_self_edge;
        let is_mutual = scc_members.len() > 1;
        let scc_set: BTreeSet<usize> = scc_members.iter().copied().collect();
        let cycle_calls: Vec<&RecursiveCallSite> = all_calls[u]
            .iter()
            .filter(|c| scc_set.contains(&c.callee_idx))
            .collect();

        match f.decreases {
            Some(measure_expr) => {
                // 1. Validate that every free variable identifier in `decreases` is a declared parameter.
                let mut measure_vars = BTreeSet::new();
                collect_measure_var_idents(&measure_expr.node, &mut measure_vars);

                let unknown_vars: Vec<String> = measure_vars
                    .iter()
                    .filter(|v| !param_set.contains(v.as_str()))
                    .cloned()
                    .collect();

                if !unknown_vars.is_empty() {
                    let valid_params = if param_names.is_empty() {
                        "<none>".to_string()
                    } else {
                        param_names.join(", ")
                    };
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_LEAN_TERMINATION_UNPROVED",
                            OvenVerdict::Underbaked,
                            measure_expr.span,
                            format!(
                                "function '{}' declares `decreases {}` referencing undeclared identifier(s) [{}] (parameters: [{valid_params}])",
                                f.name,
                                format_expr(&measure_expr.node),
                                unknown_vars.join(", ")
                            ),
                        )
                        .with_cause(BurnCause::CapabilityGap)
                        .with_repair(format!(
                            "Specify a `decreases` measure using only parameter(s) of '{}' ({valid_params}).",
                            f.name
                        )),
                    );
                    continue;
                }

                // 2. If the function is in a recursive SCC, every cycle call must strictly decrease
                //    the declared measure, and signed `Int` measures must be proven non-negative.
                if is_recursive && !cycle_calls.is_empty() {
                    if measure_vars.is_empty() {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_LEAN_TERMINATION_UNPROVED",
                                OvenVerdict::Underbaked,
                                measure_expr.span,
                                format!(
                                    "recursive function '{}' declares constant `decreases {}` which cannot strictly decrease on recursive calls",
                                    f.name,
                                    format_expr(&measure_expr.node)
                                ),
                            )
                            .with_cause(BurnCause::CapabilityGap)
                            .with_repair(format!(
                                "Specify a parameter-dependent `decreases` measure for '{}'.",
                                f.name
                            )),
                        );
                        continue;
                    }

                    let uses_signed_int =
                        measure_uses_signed_int(&measure_expr.node, &param_map, aliases);
                    for call in &cycle_calls {
                        // DS:EXT-GW5-146: reject signed `Int` decreases measures unless statically
                        // proven non-negative at the recursive call site.
                        if uses_signed_int
                            && !measure_proven_nonneg(
                                &measure_expr.node,
                                &param_map,
                                aliases,
                                &call.nonneg_vars,
                                &call.nonneg_diffs,
                            )
                        {
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_LEAN_TERMINATION_UNPROVED",
                                    OvenVerdict::Underbaked,
                                    call.span,
                                    format!(
                                        "function '{}' declares signed `Int` termination measure `decreases {}` which is not proven non-negative at recursive call",
                                        f.name,
                                        format_expr(&measure_expr.node)
                                    ),
                                )
                                .with_cause(BurnCause::CapabilityGap)
                                .with_repair(format!(
                                    "Type the measure parameter(s) as `Nat`/`UInt` or guard the recursive call with a non-negative base case (e.g. `if {} <= 0: return ...`).",
                                    format_expr(&measure_expr.node)
                                )),
                            );
                            continue;
                        }

                        if call.callee_idx == u {
                            if !measure_strictly_decreases(
                                &measure_expr.node,
                                &param_names,
                                &call.resolved_args,
                            ) {
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_LEAN_TERMINATION_UNPROVED",
                                        OvenVerdict::Underbaked,
                                        call.span,
                                        format!(
                                            "recursive call to '{}' does not strictly decrease declared measure `decreases {}`",
                                            f.name,
                                            format_expr(&measure_expr.node)
                                        ),
                                    )
                                    .with_cause(BurnCause::CapabilityGap)
                                    .with_repair(format!(
                                        "Pass a strictly smaller argument for `{}` on every recursive call to '{}' (e.g. `n - 1`, `n / 2`, `a % b`, or `xs[1..]`).",
                                        format_expr(&measure_expr.node),
                                        f.name
                                    )),
                                );
                            }
                        } else {
                            let callee = &scope_fns[call.callee_idx];
                            if let Some(callee_measure) = callee.decreases {
                                let callee_params: Vec<&str> =
                                    callee.params.iter().map(|p| p.name.as_str()).collect();
                                if !mutual_measure_strictly_decreases(
                                    &measure_expr.node,
                                    &callee_measure.node,
                                    &callee_params,
                                    &call.resolved_args,
                                ) {
                                    diags.push(
                                        DiagnosticEnvelope::error(
                                            "E_LEAN_TERMINATION_UNPROVED",
                                            OvenVerdict::Underbaked,
                                            call.span,
                                            format!(
                                                "mutually recursive call from '{}' to '{}' does not strictly decrease declared measure `decreases {}`",
                                                f.name,
                                                callee.name,
                                                format_expr(&measure_expr.node)
                                            ),
                                        )
                                        .with_cause(BurnCause::CapabilityGap)
                                        .with_repair(format!(
                                            "Pass arguments to '{}' so its `decreases {}` measure is strictly smaller than '{}'s `decreases {}`.",
                                            callee.name,
                                            format_expr(&callee_measure.node),
                                            f.name,
                                            format_expr(&measure_expr.node)
                                        )),
                                    );
                                }
                            }
                        }
                    }
                }
            }
            None => {
                // At L3, directly and mutually recursive functions require an explicit `decreases` measure.
                if level == Level::L3 && is_recursive {
                    let hint_param = param_names.first().copied().unwrap_or("n");
                    let message = if is_mutual {
                        let cycle_names: Vec<&str> =
                            scc_members.iter().map(|&i| scope_fns[i].name).collect();
                        format!(
                            "mutually recursive function '{}' (cycle: [{}]) lacks a `decreases` termination measure required at level L3",
                            f.name,
                            cycle_names.join(", ")
                        )
                    } else {
                        format!(
                            "directly recursive function '{}' lacks a `decreases` termination measure required at level L3",
                            f.name
                        )
                    };
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_LEAN_TERMINATION_UNPROVED",
                            OvenVerdict::Underbaked,
                            f.span,
                            message,
                        )
                        .with_cause(BurnCause::CapabilityGap)
                        .with_repair(format!(
                            "Add a `decreases` measure to '{}' (e.g. `fn {}(...) decreases {hint_param}:`) whose measure strictly decreases on every recursive call.",
                            f.name, f.name
                        )),
                    );
                }
            }
        }
    }
}

fn compute_call_sccs(adj: &[Vec<usize>]) -> Vec<Vec<usize>> {
    struct Tarjan<'a> {
        adj: &'a [Vec<usize>],
        index: usize,
        indices: Vec<Option<usize>>,
        lowlink: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        sccs: Vec<Vec<usize>>,
    }
    impl<'a> Tarjan<'a> {
        fn strongconnect(&mut self, v: usize) {
            self.indices[v] = Some(self.index);
            self.lowlink[v] = self.index;
            self.index += 1;
            self.stack.push(v);
            self.on_stack[v] = true;

            for &w in &self.adj[v] {
                if self.indices[w].is_none() {
                    self.strongconnect(w);
                    self.lowlink[v] = self.lowlink[v].min(self.lowlink[w]);
                } else if self.on_stack[w] {
                    if let Some(w_idx) = self.indices[w] {
                        self.lowlink[v] = self.lowlink[v].min(w_idx);
                    }
                }
            }

            if Some(self.lowlink[v]) == self.indices[v] {
                let mut scc = Vec::new();
                while let Some(w) = self.stack.pop() {
                    self.on_stack[w] = false;
                    scc.push(w);
                    if w == v {
                        break;
                    }
                }
                scc.sort();
                self.sccs.push(scc);
            }
        }
    }

    let n = adj.len();
    let mut state = Tarjan {
        adj,
        index: 0,
        indices: vec![None; n],
        lowlink: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        sccs: Vec::new(),
    };
    for v in 0..n {
        if state.indices[v].is_none() {
            state.strongconnect(v);
        }
    }
    state.sccs
}

fn param_is_unsigned_type(param: &Param, aliases: &TypeAliasTable) -> bool {
    let Some(ty) = &param.ty else {
        return false;
    };
    match canonicalize_type(ty, aliases) {
        CanonType::Nat | CanonType::Byte | CanonType::Bits(_) | CanonType::Word(_) => true,
        CanonType::Named(name) => {
            let last = name.rsplit('.').next().unwrap_or(name.as_str());
            matches!(
                last,
                "Nat" | "UInt" | "U8" | "U16" | "U32" | "U64" | "U128" | "USize" | "Usize"
            )
        }
        _ => false,
    }
}

fn param_is_signed_int_type(param: &Param, aliases: &TypeAliasTable) -> bool {
    let Some(ty) = &param.ty else {
        return false;
    };
    match canonicalize_type(ty, aliases) {
        CanonType::Int => true,
        CanonType::Named(name) => {
            let last = name.rsplit('.').next().unwrap_or(name.as_str());
            matches!(last, "Int" | "I8" | "I16" | "I32" | "I64" | "I128")
        }
        _ => false,
    }
}

fn measure_uses_signed_int(
    expr: &Expr,
    param_map: &BTreeMap<&str, &Param>,
    aliases: &TypeAliasTable,
) -> bool {
    match expr {
        Expr::Ident(name) => param_map
            .get(name.as_str())
            .is_some_and(|p| param_is_signed_int_type(p, aliases)),
        Expr::Call { callee, args, .. } => {
            if matches!(
                callee_base_name(&callee.node),
                Some("len" | "size" | "card" | "abs" | "bit_len" | "bitlen" | "popcount")
            ) {
                false
            } else {
                args.iter()
                    .any(|a| measure_uses_signed_int(&a.value.node, param_map, aliases))
            }
        }
        Expr::Card(_) => false,
        Expr::Field { field, .. } if matches!(field.as_str(), "len" | "length" | "size") => false,
        Expr::Binary { lhs, rhs, .. } => {
            measure_uses_signed_int(&lhs.node, param_map, aliases)
                || measure_uses_signed_int(&rhs.node, param_map, aliases)
        }
        Expr::Tuple(xs) => xs
            .iter()
            .any(|x| measure_uses_signed_int(&x.node, param_map, aliases)),
        Expr::Unary { expr: inner, .. } => {
            measure_uses_signed_int(&inner.node, param_map, aliases)
        }
        _ => false,
    }
}

fn measure_proven_nonneg(
    expr: &Expr,
    param_map: &BTreeMap<&str, &Param>,
    aliases: &TypeAliasTable,
    nonneg_vars: &BTreeSet<String>,
    nonneg_diffs: &BTreeSet<(String, String)>,
) -> bool {
    match expr {
        Expr::Int(n) => *n >= 0,
        Expr::BigInt(raw) => !raw.trim().starts_with('-'),
        Expr::Ident(name) => {
            nonneg_vars.contains(name)
                || param_map
                    .get(name.as_str())
                    .is_some_and(|p| param_is_unsigned_type(p, aliases))
        }
        Expr::Card(_) => true,
        Expr::Field { field, .. } if matches!(field.as_str(), "len" | "length" | "size") => true,
        Expr::Call { callee, .. }
            if matches!(
                callee_base_name(&callee.node),
                Some("len" | "size" | "card" | "abs" | "bit_len" | "bitlen" | "popcount")
            ) =>
        {
            true
        }
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            measure_proven_nonneg(&lhs.node, param_map, aliases, nonneg_vars, nonneg_diffs)
                && measure_proven_nonneg(&rhs.node, param_map, aliases, nonneg_vars, nonneg_diffs)
        }
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => {
            if let (Expr::Ident(a), Expr::Ident(b)) = (&lhs.node, &rhs.node) {
                if nonneg_diffs.contains(&(a.clone(), b.clone())) {
                    return true;
                }
            }
            measure_proven_nonneg(&lhs.node, param_map, aliases, nonneg_vars, nonneg_diffs)
                && eval_const_i128(&rhs.node).is_some_and(|k| k <= 0)
        }
        Expr::Tuple(xs) => xs
            .iter()
            .all(|x| measure_proven_nonneg(&x.node, param_map, aliases, nonneg_vars, nonneg_diffs)),
        _ => false,
    }
}

fn stmt_always_exits(stmts: &[Spanned<Stmt>]) -> bool {
    let Some(last) = stmts.last() else {
        return false;
    };
    match &last.node {
        Stmt::Return(_) | Stmt::Abort(_) | Stmt::Break(_) | Stmt::Continue => true,
        Stmt::If {
            then_branch,
            else_branch: Some(eb),
            ..
        } => stmt_always_exits(then_branch) && stmt_always_exits(eb),
        _ => false,
    }
}

fn mutual_measure_strictly_decreases(
    caller_measure: &Expr,
    callee_measure: &Expr,
    callee_params: &[&str],
    call_args: &[(Option<String>, Expr)],
) -> bool {
    let mut subst = BTreeMap::new();
    for p in callee_params {
        if let Some(arg) = call_arg_for_param(p, callee_params, call_args) {
            subst.insert((*p).to_string(), arg.clone());
        }
    }
    let instantiated = substitute_locals(callee_measure, &subst, 4);
    expr_strictly_smaller_than_measure(&instantiated, caller_measure)
}

fn expr_strictly_smaller_than_measure(inst: &Expr, caller_measure: &Expr) -> bool {
    match caller_measure {
        Expr::Ident(u_var) => expr_strictly_smaller_than_var(inst, u_var),
        Expr::Call { callee, args, .. }
            if matches!(
                callee_base_name(&callee.node),
                Some("len" | "size" | "card" | "bit_len" | "bitlen")
            ) && args.len() == 1 =>
        {
            if let (
                Expr::Ident(u_var),
                Expr::Call {
                    callee: c2,
                    args: a2,
                    ..
                },
            ) = (&args[0].value.node, inst)
            {
                callee_base_name(&c2.node) == callee_base_name(&callee.node)
                    && a2.len() == 1
                    && expr_strictly_smaller_collection(&a2[0].value.node, u_var)
            } else {
                false
            }
        }
        Expr::Card(inner) => match (&inner.node, inst) {
            (Expr::Ident(u_var), Expr::Card(inner2)) => {
                expr_strictly_smaller_collection(&inner2.node, u_var)
            }
            _ => false,
        },
        Expr::Tuple(u_elems) => {
            let Expr::Tuple(v_elems) = inst else {
                return false;
            };
            if u_elems.len() != v_elems.len() {
                return false;
            }
            for (u_e, v_e) in u_elems.iter().zip(v_elems.iter()) {
                if expr_strictly_smaller_than_measure(&v_e.node, &u_e.node) {
                    return true;
                }
                if v_e.node != u_e.node {
                    return false;
                }
            }
            false
        }
        _ => false,
    }
}

fn is_pure_measure_callee(name: &str) -> bool {
    matches!(
        name,
        "len" | "abs" | "size" | "card" | "min" | "max" | "bit_len" | "bitlen" | "log2"
    )
}

fn collect_measure_var_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(s) => {
            out.insert(s.clone());
        }
        Expr::Call { callee, using, args } => {
            let skip_callee = matches!(&callee.node, Expr::Ident(c) if is_pure_measure_callee(c));
            if !skip_callee {
                collect_measure_var_idents(&callee.node, out);
            }
            for (_, e) in using {
                collect_measure_var_idents(&e.node, out);
            }
            for a in args {
                collect_measure_var_idents(&a.value.node, out);
            }
        }
        Expr::Field { base, .. } => collect_measure_var_idents(&base.node, out),
        Expr::Index { base, index } => {
            collect_measure_var_idents(&base.node, out);
            collect_measure_var_idents(&index.node, out);
        }
        Expr::Slice { base, start, end } => {
            collect_measure_var_idents(&base.node, out);
            if let Some(s) = start {
                collect_measure_var_idents(&s.node, out);
            }
            if let Some(e) = end {
                collect_measure_var_idents(&e.node, out);
            }
        }
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => collect_measure_var_idents(&expr.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_measure_var_idents(&lhs.node, out);
            collect_measure_var_idents(&rhs.node, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_measure_var_idents(&x.node, out);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_measure_var_idents(&cond.node, out);
            collect_measure_var_idents(&then_expr.node, out);
            collect_measure_var_idents(&else_expr.node, out);
        }
        _ => {}
    }
}

fn collect_scope_calls(
    fn_idx_by_name: &BTreeMap<&str, usize>,
    stmts: &[Spanned<Stmt>],
    local_defs: &mut BTreeMap<String, Expr>,
    nonneg: &mut NonnegCtx,
    out: &mut Vec<RecursiveCallSite>,
) {
    for stmt in stmts {
        match &stmt.node {
            Stmt::Assign { pattern, value, .. } => {
                collect_scope_calls_expr(
                    fn_idx_by_name,
                    &value.node,
                    value.span,
                    local_defs,
                    nonneg,
                    out,
                );
                let resolved_val = substitute_locals(&value.node, local_defs, 4);
                match pattern {
                    Pattern::Ident(var) => {
                        local_defs.insert(var.clone(), resolved_val);
                        nonneg.invalidate(var);
                    }
                    other => {
                        let mut bound = Vec::new();
                        collect_pattern_idents(other, &mut bound);
                        for b in bound {
                            local_defs.remove(&b);
                            nonneg.invalidate(&b);
                        }
                    }
                }
            }
            Stmt::Sample { pattern, dist } => {
                collect_scope_calls_expr(
                    fn_idx_by_name,
                    &dist.node,
                    dist.span,
                    local_defs,
                    nonneg,
                    out,
                );
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for b in bound {
                    local_defs.remove(&b);
                    nonneg.invalidate(&b);
                }
            }
            Stmt::Recv {
                pattern, source, ..
            } => {
                collect_scope_calls_expr(
                    fn_idx_by_name,
                    &source.node,
                    source.span,
                    local_defs,
                    nonneg,
                    out,
                );
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for b in bound {
                    local_defs.remove(&b);
                    nonneg.invalidate(&b);
                }
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                collect_scope_calls_expr(
                    fn_idx_by_name,
                    &cond.node,
                    cond.span,
                    local_defs,
                    nonneg,
                    out,
                );
                nonneg.extract_cond(&cond.node, false);
            }
            Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
                collect_scope_calls_expr(
                    fn_idx_by_name,
                    &e.node,
                    e.span,
                    local_defs,
                    nonneg,
                    out,
                );
            }
            Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
                collect_scope_calls_expr(
                    fn_idx_by_name,
                    &msg.node,
                    msg.span,
                    local_defs,
                    nonneg,
                    out,
                );
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                collect_scope_calls_expr(
                    fn_idx_by_name,
                    &e.node,
                    e.span,
                    local_defs,
                    nonneg,
                    out,
                );
            }
            Stmt::Print(xs) | Stmt::Log(xs) => {
                for x in xs {
                    collect_scope_calls_expr(
                        fn_idx_by_name,
                        &x.node,
                        x.span,
                        local_defs,
                        nonneg,
                        out,
                    );
                }
            }
            Stmt::For { var, iter, body } => {
                collect_scope_calls_expr(
                    fn_idx_by_name,
                    &iter.node,
                    iter.span,
                    local_defs,
                    nonneg,
                    out,
                );
                let mut loop_defs = local_defs.clone();
                let mut loop_nonneg = nonneg.clone();
                let mut bound = Vec::new();
                collect_pattern_idents(var, &mut bound);
                for b in bound {
                    loop_defs.remove(&b);
                    loop_nonneg.invalidate(&b);
                }
                invalidate_mutated_locals(body, &mut loop_defs);
                invalidate_mutated_nonneg(body, &mut loop_nonneg);
                collect_scope_calls(fn_idx_by_name, body, &mut loop_defs, &mut loop_nonneg, out);
                invalidate_mutated_locals(body, local_defs);
                invalidate_mutated_nonneg(body, nonneg);
            }
            Stmt::While { cond, body, .. } => {
                invalidate_mutated_locals(body, local_defs);
                invalidate_mutated_nonneg(body, nonneg);
                collect_scope_calls_expr(
                    fn_idx_by_name,
                    &cond.node,
                    cond.span,
                    local_defs,
                    nonneg,
                    out,
                );
                let mut loop_defs = local_defs.clone();
                let mut loop_nonneg = nonneg.clone();
                loop_nonneg.extract_cond(&cond.node, false);
                collect_scope_calls(fn_idx_by_name, body, &mut loop_defs, &mut loop_nonneg, out);
                invalidate_mutated_locals(body, local_defs);
                invalidate_mutated_nonneg(body, nonneg);
            }
            Stmt::Loop { body } => {
                invalidate_mutated_locals(body, local_defs);
                invalidate_mutated_nonneg(body, nonneg);
                let mut loop_defs = local_defs.clone();
                let mut loop_nonneg = nonneg.clone();
                collect_scope_calls(fn_idx_by_name, body, &mut loop_defs, &mut loop_nonneg, out);
                invalidate_mutated_locals(body, local_defs);
                invalidate_mutated_nonneg(body, nonneg);
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                collect_scope_calls_expr(
                    fn_idx_by_name,
                    &cond.node,
                    cond.span,
                    local_defs,
                    nonneg,
                    out,
                );
                let mut then_defs = local_defs.clone();
                let mut then_nonneg = nonneg.clone();
                then_nonneg.extract_cond(&cond.node, false);
                collect_scope_calls(
                    fn_idx_by_name,
                    then_branch,
                    &mut then_defs,
                    &mut then_nonneg,
                    out,
                );
                let then_exits = stmt_always_exits(then_branch);
                if let Some(eb) = else_branch {
                    let mut else_defs = local_defs.clone();
                    let mut else_nonneg = nonneg.clone();
                    else_nonneg.extract_cond(&cond.node, true);
                    collect_scope_calls(fn_idx_by_name, eb, &mut else_defs, &mut else_nonneg, out);
                    let else_exits = stmt_always_exits(eb);
                    local_defs.retain(|k, v| {
                        then_defs.get(k) == Some(v) && else_defs.get(k) == Some(v)
                    });
                    if then_exits && !else_exits {
                        *nonneg = else_nonneg;
                    } else if else_exits && !then_exits {
                        *nonneg = then_nonneg;
                    } else {
                        invalidate_mutated_nonneg(then_branch, nonneg);
                        invalidate_mutated_nonneg(eb, nonneg);
                    }
                } else if then_exits {
                    nonneg.extract_cond(&cond.node, true);
                } else {
                    invalidate_mutated_locals(then_branch, local_defs);
                    invalidate_mutated_nonneg(then_branch, nonneg);
                }
            }
            Stmt::Match { scrutinee, arms } => {
                collect_scope_calls_expr(
                    fn_idx_by_name,
                    &scrutinee.node,
                    scrutinee.span,
                    local_defs,
                    nonneg,
                    out,
                );
                for (pat, arm_body) in arms {
                    let mut arm_defs = local_defs.clone();
                    let mut arm_nonneg = nonneg.clone();
                    let mut bound = Vec::new();
                    collect_pattern_idents(pat, &mut bound);
                    for b in bound {
                        arm_defs.remove(&b);
                        arm_nonneg.invalidate(&b);
                    }
                    collect_scope_calls(
                        fn_idx_by_name,
                        arm_body,
                        &mut arm_defs,
                        &mut arm_nonneg,
                        out,
                    );
                    invalidate_mutated_locals(arm_body, local_defs);
                    invalidate_mutated_nonneg(arm_body, nonneg);
                }
            }
            _ => {}
        }
    }
}

fn invalidate_mutated_nonneg(stmts: &[Spanned<Stmt>], nonneg: &mut NonnegCtx) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, .. }
            | Stmt::Sample { pattern, .. }
            | Stmt::Recv { pattern, .. } => {
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for b in bound {
                    nonneg.invalidate(&b);
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                invalidate_mutated_nonneg(body, nonneg);
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                invalidate_mutated_nonneg(then_branch, nonneg);
                if let Some(eb) = else_branch {
                    invalidate_mutated_nonneg(eb, nonneg);
                }
            }
            Stmt::Match { arms, .. } => {
                for (_, b) in arms {
                    invalidate_mutated_nonneg(b, nonneg);
                }
            }
            _ => {}
        }
    }
}

fn invalidate_mutated_locals(stmts: &[Spanned<Stmt>], defs: &mut BTreeMap<String, Expr>) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, .. }
            | Stmt::Sample { pattern, .. }
            | Stmt::Recv { pattern, .. } => {
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for b in bound {
                    defs.remove(&b);
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                invalidate_mutated_locals(body, defs);
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                invalidate_mutated_locals(then_branch, defs);
                if let Some(eb) = else_branch {
                    invalidate_mutated_locals(eb, defs);
                }
            }
            Stmt::Match { arms, .. } => {
                for (_, b) in arms {
                    invalidate_mutated_locals(b, defs);
                }
            }
            _ => {}
        }
    }
}

fn collect_scope_calls_expr(
    fn_idx_by_name: &BTreeMap<&str, usize>,
    expr: &Expr,
    span: Span,
    local_defs: &BTreeMap<String, Expr>,
    nonneg: &NonnegCtx,
    out: &mut Vec<RecursiveCallSite>,
) {
    match expr {
        Expr::Call {
            callee,
            using,
            args,
        } => {
            if let Expr::Ident(c) = &callee.node {
                if let Some(&callee_idx) = fn_idx_by_name.get(c.as_str()) {
                    let resolved_args = args
                        .iter()
                        .map(|a| {
                            (
                                a.name.clone(),
                                substitute_locals(&a.value.node, local_defs, 4),
                            )
                        })
                        .collect();
                    out.push(RecursiveCallSite {
                        callee_idx,
                        span,
                        resolved_args,
                        nonneg_vars: nonneg.vars.clone(),
                        nonneg_diffs: nonneg.diffs.clone(),
                    });
                }
            }
            collect_scope_calls_expr(
                fn_idx_by_name,
                &callee.node,
                callee.span,
                local_defs,
                nonneg,
                out,
            );
            for (_, e) in using {
                collect_scope_calls_expr(fn_idx_by_name, &e.node, e.span, local_defs, nonneg, out);
            }
            for a in args {
                collect_scope_calls_expr(
                    fn_idx_by_name,
                    &a.value.node,
                    a.value.span,
                    local_defs,
                    nonneg,
                    out,
                );
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_scope_calls_expr(fn_idx_by_name, &lhs.node, lhs.span, local_defs, nonneg, out);
            collect_scope_calls_expr(fn_idx_by_name, &rhs.node, rhs.span, local_defs, nonneg, out);
        }
        Expr::Unary { expr: inner, .. }
        | Expr::InlineSample(inner)
        | Expr::Card(inner)
        | Expr::Prob(inner) => {
            collect_scope_calls_expr(
                fn_idx_by_name,
                &inner.node,
                inner.span,
                local_defs,
                nonneg,
                out,
            );
        }
        Expr::Field { base, .. } => {
            collect_scope_calls_expr(
                fn_idx_by_name,
                &base.node,
                base.span,
                local_defs,
                nonneg,
                out,
            );
        }
        Expr::Index { base, index } => {
            collect_scope_calls_expr(
                fn_idx_by_name,
                &base.node,
                base.span,
                local_defs,
                nonneg,
                out,
            );
            collect_scope_calls_expr(
                fn_idx_by_name,
                &index.node,
                index.span,
                local_defs,
                nonneg,
                out,
            );
        }
        Expr::Slice { base, start, end } => {
            collect_scope_calls_expr(
                fn_idx_by_name,
                &base.node,
                base.span,
                local_defs,
                nonneg,
                out,
            );
            if let Some(s) = start {
                collect_scope_calls_expr(fn_idx_by_name, &s.node, s.span, local_defs, nonneg, out);
            }
            if let Some(e) = end {
                collect_scope_calls_expr(fn_idx_by_name, &e.node, e.span, local_defs, nonneg, out);
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_scope_calls_expr(fn_idx_by_name, &x.node, x.span, local_defs, nonneg, out);
            }
        }
        Expr::Map(pairs) => {
            for (k, v) in pairs {
                collect_scope_calls_expr(fn_idx_by_name, &k.node, k.span, local_defs, nonneg, out);
                collect_scope_calls_expr(fn_idx_by_name, &v.node, v.span, local_defs, nonneg, out);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_scope_calls_expr(
                fn_idx_by_name,
                &cond.node,
                cond.span,
                local_defs,
                nonneg,
                out,
            );
            let mut then_nonneg = nonneg.clone();
            then_nonneg.extract_cond(&cond.node, false);
            collect_scope_calls_expr(
                fn_idx_by_name,
                &then_expr.node,
                then_expr.span,
                local_defs,
                &then_nonneg,
                out,
            );
            let mut else_nonneg = nonneg.clone();
            else_nonneg.extract_cond(&cond.node, true);
            collect_scope_calls_expr(
                fn_idx_by_name,
                &else_expr.node,
                else_expr.span,
                local_defs,
                &else_nonneg,
                out,
            );
        }
        Expr::Lambda { params, body } => {
            let mut inner_defs = local_defs.clone();
            let mut inner_nonneg = nonneg.clone();
            for p in params {
                inner_defs.remove(&p.name);
                inner_nonneg.invalidate(&p.name);
            }
            match body {
                LambdaBody::Expr(e) => {
                    collect_scope_calls_expr(
                        fn_idx_by_name,
                        &e.node,
                        e.span,
                        &inner_defs,
                        &inner_nonneg,
                        out,
                    );
                }
                LambdaBody::Block(stmts) => {
                    collect_scope_calls(
                        fn_idx_by_name,
                        stmts,
                        &mut inner_defs,
                        &mut inner_nonneg,
                        out,
                    );
                }
            }
        }
        _ => {}
    }
}

fn substitute_locals(expr: &Expr, defs: &BTreeMap<String, Expr>, depth: usize) -> Expr {
    if depth == 0 || defs.is_empty() {
        return expr.clone();
    }
    match expr {
        Expr::Ident(name) => match defs.get(name) {
            Some(bound) => substitute_locals(bound, defs, depth - 1),
            None => expr.clone(),
        },
        Expr::Unary { op, expr: inner } => Expr::Unary {
            op: *op,
            expr: Box::new(Spanned::new(
                substitute_locals(&inner.node, defs, depth),
                inner.span,
            )),
        },
        Expr::Binary { op, lhs, rhs } => Expr::Binary {
            op: *op,
            lhs: Box::new(Spanned::new(
                substitute_locals(&lhs.node, defs, depth),
                lhs.span,
            )),
            rhs: Box::new(Spanned::new(
                substitute_locals(&rhs.node, defs, depth),
                rhs.span,
            )),
        },
        Expr::Call { callee, using, args } => Expr::Call {
            callee: Box::new(Spanned::new(
                substitute_locals(&callee.node, defs, depth),
                callee.span,
            )),
            using: using
                .iter()
                .map(|(k, e)| (k.clone(), Spanned::new(substitute_locals(&e.node, defs, depth), e.span)))
                .collect(),
            args: args
                .iter()
                .map(|a| CallArg {
                    name: a.name.clone(),
                    value: Spanned::new(
                        substitute_locals(&a.value.node, defs, depth),
                        a.value.span,
                    ),
                })
                .collect(),
        },
        Expr::Slice { base, start, end } => Expr::Slice {
            base: Box::new(Spanned::new(
                substitute_locals(&base.node, defs, depth),
                base.span,
            )),
            start: start.as_ref().map(|s| {
                Box::new(Spanned::new(
                    substitute_locals(&s.node, defs, depth),
                    s.span,
                ))
            }),
            end: end.as_ref().map(|e| {
                Box::new(Spanned::new(
                    substitute_locals(&e.node, defs, depth),
                    e.span,
                ))
            }),
        },
        Expr::Field { base, field } => Expr::Field {
            base: Box::new(Spanned::new(
                substitute_locals(&base.node, defs, depth),
                base.span,
            )),
            field: field.clone(),
        },
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => Expr::IfExpr {
            cond: Box::new(Spanned::new(
                substitute_locals(&cond.node, defs, depth),
                cond.span,
            )),
            then_expr: Box::new(Spanned::new(
                substitute_locals(&then_expr.node, defs, depth),
                then_expr.span,
            )),
            else_expr: Box::new(Spanned::new(
                substitute_locals(&else_expr.node, defs, depth),
                else_expr.span,
            )),
        },
        other => other.clone(),
    }
}

fn call_arg_for_param<'a>(
    param_name: &str,
    param_names: &[&str],
    call_args: &'a [(Option<String>, Expr)],
) -> Option<&'a Expr> {
    if let Some((_, expr)) = call_args
        .iter()
        .find(|(n, _)| n.as_deref() == Some(param_name))
    {
        return Some(expr);
    }
    let idx = param_names.iter().position(|&p| p == param_name)?;
    call_args.get(idx).map(|(_, e)| e)
}

fn eval_const_i128(expr: &Expr) -> Option<i128> {
    match expr {
        Expr::Int(n) => Some(*n),
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => eval_const_i128(&inner.node)?.checked_neg(),
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_const_i128(&lhs.node)?;
            let r = eval_const_i128(&rhs.node)?;
            match op {
                BinOp::Add => l.checked_add(r),
                BinOp::Sub => l.checked_sub(r),
                BinOp::Mul => l.checked_mul(r),
                BinOp::Div if r != 0 => l.checked_div(r),
                BinOp::Mod if r != 0 => l.checked_rem(r),
                _ => None,
            }
        }
        _ => None,
    }
}

fn measure_strictly_decreases(
    measure: &Expr,
    param_names: &[&str],
    call_args: &[(Option<String>, Expr)],
) -> bool {
    match measure {
        // Lexicographic tuple measure: `decreases (a, b, ...)`
        Expr::Tuple(elems) => {
            for elem in elems {
                if measure_strictly_decreases(&elem.node, param_names, call_args) {
                    return true;
                }
                if !measure_stays_unchanged(&elem.node, param_names, call_args) {
                    return false;
                }
            }
            false
        }
        // Simple parameter measure: `decreases n`
        Expr::Ident(p) => {
            let Some(arg) = call_arg_for_param(p, param_names, call_args) else {
                return false;
            };
            expr_strictly_smaller_than_var(arg, p)
        }
        // Length measure: `decreases len(xs)` / `decreases |xs|` / `decreases xs.len`
        Expr::Call { callee, args, .. }
            if matches!(
                callee_base_name(&callee.node),
                Some("len" | "size" | "card" | "bit_len" | "bitlen")
            ) && args.len() == 1 =>
        {
            if let Expr::Ident(p) = &args[0].value.node {
                let Some(arg) = call_arg_for_param(p, param_names, call_args) else {
                    return false;
                };
                expr_strictly_smaller_collection(arg, p)
            } else {
                false
            }
        }
        Expr::Card(inner) => {
            if let Expr::Ident(p) = &inner.node {
                let Some(arg) = call_arg_for_param(p, param_names, call_args) else {
                    return false;
                };
                expr_strictly_smaller_collection(arg, p)
            } else {
                false
            }
        }
        Expr::Field { base, field } if field == "len" || field == "length" => {
            if let Expr::Ident(p) = &base.node {
                let Some(arg) = call_arg_for_param(p, param_names, call_args) else {
                    return false;
                };
                expr_strictly_smaller_collection(arg, p)
            } else {
                false
            }
        }
        // Difference measure: `decreases hi - lo` or `decreases len(xs) - i`
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => {
            let lhs_dec = measure_strictly_decreases(&lhs.node, param_names, call_args);
            let lhs_leq = lhs_dec || measure_stays_leq(&lhs.node, param_names, call_args);
            let rhs_inc = measure_strictly_increases(&rhs.node, param_names, call_args);
            let rhs_geq = rhs_inc || measure_stays_unchanged(&rhs.node, param_names, call_args);
            (lhs_dec && rhs_geq) || (lhs_leq && rhs_inc)
        }
        // Sum measure: `decreases a + b`
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            let lhs_dec = measure_strictly_decreases(&lhs.node, param_names, call_args);
            let rhs_dec = measure_strictly_decreases(&rhs.node, param_names, call_args);
            let lhs_leq = lhs_dec || measure_stays_leq(&lhs.node, param_names, call_args);
            let rhs_leq = rhs_dec || measure_stays_leq(&rhs.node, param_names, call_args);
            (lhs_dec && rhs_leq) || (lhs_leq && rhs_dec)
        }
        _ => false,
    }
}

fn measure_stays_unchanged(
    measure: &Expr,
    param_names: &[&str],
    call_args: &[(Option<String>, Expr)],
) -> bool {
    match measure {
        Expr::Ident(p) => call_arg_for_param(p, param_names, call_args)
            .is_some_and(|arg| matches!(arg, Expr::Ident(v) if v == p)),
        Expr::Call { callee, args, .. }
            if matches!(
                callee_base_name(&callee.node),
                Some("len" | "size" | "card" | "bit_len" | "bitlen")
            ) && args.len() == 1 =>
        {
            measure_stays_unchanged(&args[0].value.node, param_names, call_args)
        }
        Expr::Card(inner) | Expr::Field { base: inner, .. } => {
            measure_stays_unchanged(&inner.node, param_names, call_args)
        }
        _ => false,
    }
}

fn measure_stays_leq(
    measure: &Expr,
    param_names: &[&str],
    call_args: &[(Option<String>, Expr)],
) -> bool {
    if measure_stays_unchanged(measure, param_names, call_args)
        || measure_strictly_decreases(measure, param_names, call_args)
    {
        return true;
    }
    if let Expr::Ident(p) = measure {
        if let Some(arg) = call_arg_for_param(p, param_names, call_args) {
            return expr_leq_var(arg, p);
        }
    }
    false
}

fn measure_strictly_increases(
    measure: &Expr,
    param_names: &[&str],
    call_args: &[(Option<String>, Expr)],
) -> bool {
    let Expr::Ident(p) = measure else {
        return false;
    };
    let Some(arg) = call_arg_for_param(p, param_names, call_args) else {
        return false;
    };
    expr_strictly_greater_than_var(arg, p)
}

fn expr_leq_var(expr: &Expr, var: &str) -> bool {
    if matches!(expr, Expr::Ident(v) if v == var) {
        return true;
    }
    if expr_strictly_smaller_than_var(expr, var) {
        return true;
    }
    match expr {
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => expr_leq_var(&lhs.node, var) && eval_const_i128(&rhs.node).is_some_and(|k| k >= 0),
        Expr::Binary {
            op: BinOp::Div,
            lhs,
            rhs,
        } => expr_leq_var(&lhs.node, var) && eval_const_i128(&rhs.node).is_some_and(|k| k >= 1),
        Expr::Binary {
            op: BinOp::Shr,
            lhs,
            rhs,
        } => expr_leq_var(&lhs.node, var) && eval_const_i128(&rhs.node).is_some_and(|k| k >= 0),
        _ => false,
    }
}

fn expr_strictly_smaller_than_var(expr: &Expr, var: &str) -> bool {
    match expr {
        // Subtraction: `var - k` with `k >= 1` (or `smaller - k` with `k >= 0`)
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => {
            if let Some(k) = eval_const_i128(&rhs.node) {
                if k >= 1 && expr_leq_var(&lhs.node, var) {
                    return true;
                }
                if k >= 0 && expr_strictly_smaller_than_var(&lhs.node, var) {
                    return true;
                }
            }
            false
        }
        // Division: `var / k` with `k >= 2` (or `smaller / k` with `k >= 1`)
        Expr::Binary {
            op: BinOp::Div,
            lhs,
            rhs,
        } => {
            if let Some(k) = eval_const_i128(&rhs.node) {
                if k >= 2 && expr_leq_var(&lhs.node, var) {
                    return true;
                }
                if k >= 1 && expr_strictly_smaller_than_var(&lhs.node, var) {
                    return true;
                }
            }
            false
        }
        // Bit shift right: `var >> k` with `k >= 1`
        Expr::Binary {
            op: BinOp::Shr,
            lhs,
            rhs,
        } => {
            if let Some(k) = eval_const_i128(&rhs.node) {
                if k >= 1 && expr_leq_var(&lhs.node, var) {
                    return true;
                }
                if k >= 0 && expr_strictly_smaller_than_var(&lhs.node, var) {
                    return true;
                }
            }
            false
        }
        // Remainder / Euclidean GCD: `a % var` is strictly `< var` for `var > 0`
        Expr::Binary {
            op: BinOp::Mod,
            rhs,
            ..
        } => expr_leq_var(&rhs.node, var),
        // Conditional expression: strictly smaller iff both branches strictly decrease
        Expr::IfExpr {
            then_expr,
            else_expr,
            ..
        } => {
            expr_strictly_smaller_than_var(&then_expr.node, var)
                && expr_strictly_smaller_than_var(&else_expr.node, var)
        }
        // Collection shrinking when parameter itself is used as measure (`decreases xs`)
        other => expr_strictly_smaller_collection(other, var),
    }
}

fn expr_strictly_smaller_collection(expr: &Expr, var: &str) -> bool {
    match expr {
        // Slice: `xs[1..]`, `xs[k..]` (k >= 1), `xs[..len(xs) - 1]`, `xs[0..len(xs) - k]`
        Expr::Slice { base, start, end } if matches!(&base.node, Expr::Ident(v) if v == var) => {
            let start_advances = start
                .as_ref()
                .and_then(|s| eval_const_i128(&s.node))
                .is_some_and(|k| k >= 1);
            let end_shrinks = end
                .as_ref()
                .is_some_and(|e| expr_strictly_smaller_than_len_of(&e.node, var));
            start_advances || end_shrinks
        }
        // `tail(xs)`, `rest(xs)`, `pop(xs)`, `drop(xs, k>=1)`, `xs.tail()`, `xs.rest()`
        Expr::Call { callee, args, .. } => {
            match &callee.node {
                Expr::Ident(fn_name) => match fn_name.as_str() {
                    "tail" | "rest" | "init" | "pop" => {
                        args.first()
                            .is_some_and(|a| matches!(&a.value.node, Expr::Ident(v) if v == var))
                    }
                    "drop" | "skip" => {
                        args.len() >= 2
                            && matches!(&args[0].value.node, Expr::Ident(v) if v == var)
                            && eval_const_i128(&args[1].value.node).is_some_and(|k| k >= 1)
                    }
                    _ => false,
                },
                Expr::Field { base, field }
                    if matches!(&base.node, Expr::Ident(v) if v == var) =>
                {
                    matches!(field.as_str(), "tail" | "rest" | "init" | "pop")
                        || (matches!(field.as_str(), "drop" | "skip")
                            && args
                                .first()
                                .and_then(|a| eval_const_i128(&a.value.node))
                                .is_some_and(|k| k >= 1))
                }
                _ => false,
            }
        }
        Expr::IfExpr {
            then_expr,
            else_expr,
            ..
        } => {
            expr_strictly_smaller_collection(&then_expr.node, var)
                && expr_strictly_smaller_collection(&else_expr.node, var)
        }
        _ => false,
    }
}

fn is_len_of_var(expr: &Expr, var: &str) -> bool {
    match expr {
        Expr::Call { callee, args, .. }
            if matches!(callee_base_name(&callee.node), Some("len" | "size" | "card"))
                && args.len() == 1 =>
        {
            matches!(&args[0].value.node, Expr::Ident(v) if v == var)
        }
        Expr::Card(inner) => matches!(&inner.node, Expr::Ident(v) if v == var),
        Expr::Field { base, field } if field == "len" || field == "length" => {
            matches!(&base.node, Expr::Ident(v) if v == var)
        }
        _ => false,
    }
}

fn expr_strictly_smaller_than_len_of(expr: &Expr, var: &str) -> bool {
    match expr {
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => is_len_of_var(&lhs.node, var) && eval_const_i128(&rhs.node).is_some_and(|k| k >= 1),
        Expr::Binary {
            op: BinOp::Div,
            lhs,
            rhs,
        } => is_len_of_var(&lhs.node, var) && eval_const_i128(&rhs.node).is_some_and(|k| k >= 2),
        Expr::Binary {
            op: BinOp::Shr,
            lhs,
            rhs,
        } => is_len_of_var(&lhs.node, var) && eval_const_i128(&rhs.node).is_some_and(|k| k >= 1),
        _ => false,
    }
}

fn expr_strictly_greater_than_var(expr: &Expr, var: &str) -> bool {
    match expr {
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            let lhs_is_var = matches!(&lhs.node, Expr::Ident(v) if v == var)
                || expr_strictly_greater_than_var(&lhs.node, var);
            let rhs_is_var = matches!(&rhs.node, Expr::Ident(v) if v == var)
                || expr_strictly_greater_than_var(&rhs.node, var);
            (lhs_is_var && eval_const_i128(&rhs.node).is_some_and(|k| k >= 1))
                || (rhs_is_var && eval_const_i128(&lhs.node).is_some_and(|k| k >= 1))
        }
        Expr::IfExpr {
            then_expr,
            else_expr,
            ..
        } => {
            expr_strictly_greater_than_var(&then_expr.node, var)
                && expr_strictly_greater_than_var(&else_expr.node, var)
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// 16. Single top-level `level` directive (DCL-17, E_LEVEL_DUPLICATE)
// ---------------------------------------------------------------------------

fn check_single_level_directive(
    items: &[Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut first_level: Option<(Level, Span)> = None;
    for item in items {
        match &item.node {
            TopDecl::Level(lv) => {
                if let Some((prev_lv, prev_span)) = first_level {
                    let mut d = DiagnosticEnvelope::error(
                        "E_LEVEL_DUPLICATE",
                        OvenVerdict::Raw,
                        item.span,
                        format!(
                            "duplicate `level {:?}` directive (file already declared `level {:?}`)",
                            lv, prev_lv
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair("Keep a single top-level `level L0|L1|L2|L3` directive at the top of the file.");
                    d.secondary_spans
                        .push((prev_span, format!("first `level {:?}` declared here", prev_lv)));
                    diags.push(d);
                } else {
                    first_level = Some((*lv, item.span));
                }
            }
            TopDecl::Module { name, body, .. } => {
                check_nested_level_directives("module", name, body, diags);
            }
            TopDecl::Scheme { name, body, .. } => {
                check_nested_level_directives("scheme", name, body, diags);
            }
            TopDecl::Algebra { name, body, .. } => {
                check_nested_level_directives("algebra", name, body, diags);
            }
            TopDecl::Impl { .. } => {
                // D1: `impl` bodies are ignored.
            }
            TopDecl::Assumption { name, games, .. } => {
                check_nested_level_directives("assumption", name, games, diags);
            }
            _ => {}
        }
    }
}

fn check_nested_level_directives(
    container_kind: &str,
    container_name: &str,
    items: &[Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for item in items {
        match &item.node {
            TopDecl::Level(lv) => {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_LEVEL_DUPLICATE",
                        OvenVerdict::Raw,
                        item.span,
                        format!(
                            "`level {lv:?}` directive is not allowed inside {container_kind} '{container_name}'"
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair("Move the single `level` directive to the top level of the file."),
                );
            }
            TopDecl::Module { name, body, .. } => {
                check_nested_level_directives("module", name, body, diags);
            }
            TopDecl::Scheme { name, body, .. } => {
                check_nested_level_directives("scheme", name, body, diags);
            }
            TopDecl::Algebra { name, body, .. } => {
                check_nested_level_directives("algebra", name, body, diags);
            }
            TopDecl::Impl { .. } => {
                // D1: `impl` bodies are ignored.
            }
            TopDecl::Assumption { name, games, .. } => {
                check_nested_level_directives("assumption", name, games, diags);
            }
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------------
// 17. Duplicate declarations in the same scope (DCL-04, E_DUPLICATE_DECL)
// ---------------------------------------------------------------------------

fn check_duplicate_declarations(
    items: &[Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut seen: BTreeMap<&str, (&'static str, Span)> = BTreeMap::new();

    for item in items {
        let entry: Option<(&'static str, &str)> = match &item.node {
            TopDecl::Const { name, .. } => Some(("const", name.as_str())),
            TopDecl::Fn { name, .. } => Some(("fn", name.as_str())),
            TopDecl::Struct { name, fields, .. } => {
                let mut seen_fields: BTreeMap<&str, Span> = BTreeMap::new();
                for (fname, _) in fields {
                    if let Some(&prev_span) = seen_fields.get(fname.as_str()) {
                        let mut d = DiagnosticEnvelope::error(
                            "E_DUPLICATE_DECL",
                            OvenVerdict::Raw,
                            item.span,
                            format!("duplicate field '{fname}' in struct '{name}'"),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(format!(
                            "Rename or remove the duplicate field '{fname}' in struct '{name}'."
                        ));
                        d.secondary_spans
                            .push((prev_span, format!("first declaration of field '{fname}'")));
                        diags.push(d);
                    } else {
                        seen_fields.insert(fname.as_str(), item.span);
                    }
                }
                Some(("struct", name.as_str()))
            }
            TopDecl::Enum { name, variants, .. } => {
                let mut seen_variants: BTreeMap<&str, Span> = BTreeMap::new();
                for (vname, _) in variants {
                    if let Some(&prev_span) = seen_variants.get(vname.as_str()) {
                        let mut d = DiagnosticEnvelope::error(
                            "E_DUPLICATE_DECL",
                            OvenVerdict::Raw,
                            item.span,
                            format!("duplicate variant '{vname}' in enum '{name}'"),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(format!(
                            "Rename or remove the duplicate variant '{vname}' in enum '{name}'."
                        ));
                        d.secondary_spans
                            .push((prev_span, format!("first declaration of variant '{vname}'")));
                        diags.push(d);
                    } else {
                        seen_variants.insert(vname.as_str(), item.span);
                    }
                }
                Some(("enum", name.as_str()))
            }
            TopDecl::SBox { name, .. } => Some(("sbox", name.as_str())),
            TopDecl::Protocol { name, .. } => Some(("protocol", name.as_str())),
            TopDecl::SecParam { name, .. } => Some(("secparam", name.as_str())),
            TopDecl::Functionality { name, .. } => Some(("functionality", name.as_str())),
            TopDecl::Scheme { name, .. } => Some(("scheme", name.as_str())),
            TopDecl::Theorem { name, .. } => Some(("theorem", name.as_str())),
            TopDecl::Lemma { name, .. } => Some(("lemma", name.as_str())),
            TopDecl::Game { name, .. } => Some(("game", name.as_str())),
            TopDecl::Reduction { name, .. } => Some(("reduction", name.as_str())),
            TopDecl::Simulator { name, .. } => Some(("simulator", name.as_str())),
            TopDecl::Oracle { name, .. } => Some(("oracle", name.as_str())),
            TopDecl::Stub { name, .. } => Some(("stub", name.as_str())),
            TopDecl::TypeAlias { name, .. } => Some(("type", name.as_str())),
            TopDecl::Module { name, .. } => Some(("module", name.as_str())),
            TopDecl::Algebra { name, .. } => Some(("algebra", name.as_str())),
            TopDecl::Assumption { name, games, .. } => {
                // Opus R2-2: Reject duplicate (case-insensitive) game names inside an `assumption`.
                let mut seen_games: BTreeMap<String, (String, Span)> = BTreeMap::new();
                for g in games {
                    if let TopDecl::Game { name: gname, .. } = &g.node {
                        let key = gname.trim().to_ascii_lowercase();
                        if let Some((prev_name, prev_span)) = seen_games.get(&key) {
                            let mut d = DiagnosticEnvelope::error(
                                "E_DUPLICATE_DECL",
                                OvenVerdict::Raw,
                                g.span,
                                format!(
                                    "duplicate game '{gname}' in assumption '{name}' (collides with '{prev_name}')"
                                ),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError)
                            .with_repair(format!(
                                "Remove or rename the duplicate game '{gname}' in assumption '{name}' so each assumption game (e.g. Real/Ideal) is unique."
                            ));
                            d.secondary_spans
                                .push((*prev_span, format!("first declaration of game '{prev_name}'")));
                            diags.push(d);
                        } else {
                            seen_games.insert(key, (gname.clone(), g.span));
                        }
                    }
                }
                None
            }
            _ => None,
        };

        // Duplicate parameter names within a declaration (e.g. repeated `secparam lambda`).
        let params_opt: Option<&[Param]> = match &item.node {
            TopDecl::Module { params, .. }
            | TopDecl::Scheme { params, .. }
            | TopDecl::Algebra { params, .. }
            | TopDecl::Functionality { params, .. }
            | TopDecl::Protocol { params, .. }
            | TopDecl::Reduction { params, .. }
            | TopDecl::Stub { params, .. }
            | TopDecl::Oracle { params, .. }
            | TopDecl::Assumption { params, .. }
            | TopDecl::Fn { params, .. }
            | TopDecl::Sketch { params, .. }
            | TopDecl::Game { params, .. }
            | TopDecl::Lemma { params, .. }
            | TopDecl::Theorem { params, .. } => Some(params.as_slice()),
            _ => None,
        };
        if let Some(params) = params_opt {
            let mut seen_params: BTreeMap<&str, Span> = BTreeMap::new();
            for p in params {
                if let Some(&prev_span) = seen_params.get(p.name.as_str()) {
                    let mut d = DiagnosticEnvelope::error(
                        "E_DUPLICATE_DECL",
                        OvenVerdict::Raw,
                        item.span,
                        format!("duplicate parameter '{}' in declaration", p.name),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!(
                        "Rename or remove the duplicate parameter '{}'.",
                        p.name
                    ));
                    d.secondary_spans
                        .push((prev_span, format!("first declaration of parameter '{}'", p.name)));
                    diags.push(d);
                } else {
                    seen_params.insert(p.name.as_str(), item.span);
                }
            }
        }

        if let Some((kind, name)) = entry {
            if let Some(&(prev_kind, prev_span)) = seen.get(name) {
                let mut d = DiagnosticEnvelope::error(
                    "E_DUPLICATE_DECL",
                    OvenVerdict::Raw,
                    item.span,
                    format!(
                        "duplicate {kind} declaration '{name}' (already declared as {prev_kind} in this scope)"
                    ),
                )
                .with_cause(BurnCause::SyntaxOrTypeError)
                .with_repair(format!(
                    "Rename or remove the duplicate declaration '{name}' so every symbol in scope is unique."
                ));
                d.secondary_spans
                    .push((prev_span, format!("previous {prev_kind} '{name}' declared here")));
                diags.push(d);
            } else {
                seen.insert(name, (kind, item.span));
            }
        }

        // Recurse into child declaration scopes (each module/scheme/algebra has its own scope;
        // `impl` bodies are ignored per D1).
        match &item.node {
            TopDecl::Module { body, .. } | TopDecl::Algebra { body, .. } => {
                check_duplicate_declarations(body, diags);
            }
            TopDecl::Scheme { name, body, .. } => {
                check_scheme_duplicate_members(name, body, diags);
            }
            TopDecl::Impl { .. } => {}
            _ => {}
        }
    }
}

fn canonical_scheme_role_synonym(name: &str) -> Option<&'static str> {
    match name {
        "enc" | "encrypt" => Some("encrypt"),
        "dec" | "decrypt" => Some("decrypt"),
        "gen" | "keygen" => Some("keygen"),
        "encaps" | "encapsulate" => Some("encapsulate"),
        "decaps" | "decapsulate" => Some("decapsulate"),
        "mac" | "tag" => Some("tag"),
        _ => None,
    }
}

fn check_scheme_duplicate_members(
    scheme_name: &str,
    body: &[Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut seen_names: BTreeMap<&str, (&'static str, Span)> = BTreeMap::new();
    let mut seen_roles: BTreeMap<&'static str, (&str, Span)> = BTreeMap::new();

    for item in body {
        let member: Option<(&'static str, &str, bool)> = match &item.node {
            TopDecl::Fn { name, .. } => Some(("method", name.as_str(), true)),
            TopDecl::SchemeAlias { name, .. } => Some(("alias", name.as_str(), true)),
            TopDecl::Const { name, .. } => Some(("const", name.as_str(), false)),
            TopDecl::TypeAlias { name, .. } => Some(("type", name.as_str(), false)),
            TopDecl::SBox { name, .. } => Some(("sbox", name.as_str(), false)),
            TopDecl::Struct { name, .. } => Some(("struct", name.as_str(), false)),
            TopDecl::Enum { name, .. } => Some(("enum", name.as_str(), false)),
            _ => None,
        };

        let Some((kind, name, is_method_like)) = member else {
            continue;
        };

        if let Some(&(prev_kind, prev_span)) = seen_names.get(name) {
            let mut d = DiagnosticEnvelope::error(
                "E_SCHEME_DUPLICATE_METHOD",
                OvenVerdict::Raw,
                item.span,
                format!(
                    "duplicate {kind} '{name}' in scheme '{scheme_name}' (already declared as {prev_kind})"
                ),
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair(format!(
                "Remove or rename the duplicate member '{name}' in scheme '{scheme_name}'."
            ));
            d.secondary_spans.push((
                prev_span,
                format!("previous {prev_kind} '{name}' declared here"),
            ));
            diags.push(d);
            continue;
        }
        seen_names.insert(name, (kind, item.span));

        if is_method_like {
            if let Some(canon_role) = canonical_scheme_role_synonym(name) {
                if let Some(&(prev_name, prev_span)) = seen_roles.get(canon_role) {
                    let mut d = DiagnosticEnvelope::error(
                        "E_SCHEME_DUPLICATE_METHOD",
                        OvenVerdict::Raw,
                        item.span,
                        format!(
                            "conflicting role synonym '{name}' in scheme '{scheme_name}' (conflicts with '{prev_name}' for role '{canon_role}')"
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!(
                        "Keep only one method for role '{canon_role}' in scheme '{scheme_name}' (remove either '{prev_name}' or '{name}')."
                    ));
                    d.secondary_spans.push((
                        prev_span,
                        format!("previous '{canon_role}' method '{prev_name}' declared here"),
                    ));
                    diags.push(d);
                } else {
                    seen_roles.insert(canon_role, (name, item.span));
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// 18. Static Import Validation (E_IMPORT_NOT_FOUND) & Name Resolution (E_NAME_UNDEFINED)
// ---------------------------------------------------------------------------

const STD_NAMESPACES: &[&str] = &[
    "adv",
    "assump",
    "bytes",
    "classical",
    "crypto",
    "dist",
    "ec",
    "hash",
    "io",
    "lattice",
    "legacy",
    "linalg",
    "math",
    "notions",
    "oracle",
    "pk",
    "mpc",
    "poly",
    "pq",
    "proto",
    "sym",
    "text",
    "zk",
];

fn std_namespace_members(ns: &str) -> Option<&'static [&'static str]> {
    match ns {
        "sym" => Some(&["OTP"]),
        "pq" => Some(&["LWE", "MLWE", "MSIS", "SIS", "NTRU"]),
        "mpc" => Some(&["PSI", "PSI_CA", "PSI_SUM", "OT", "NSL", "TLS13"]),
        "text" => Some(&["Alpha26", "Hex", "Utf8"]),
        "bytes" => Some(&[
            "to_bytes_be",
            "to_bytes_le",
            "from_bytes_be",
            "from_bytes_le",
            "to_bits",
            "from_bits",
            "chunks",
            "reshape",
            "flatten",
            "rotl",
            "rotr",
            "pad_pkcs7",
            "unpad_pkcs7",
            "pad_10star",
            "transcript_encode",
            "xor_bytes",
        ]),
        "math" => Some(&[
            "crt",
            "egcd",
            "mod_inv",
            "mod_pow",
            "is_prime",
            "gcd",
            "lcm",
            "totient",
            "is_primitive_root",
            "find_generator",
            "sum",
            "prod",
            "zip",
            "len",
            "abs",
            "min",
            "max",
            "gf_mul",
            "GF",
            "Z",
            "rotl",
            "rotr",
            "map2d",
            "map_deep",
            "diff",
            "set_diff",
            "is_subset",
            "is_superset",
            "sym_diff",
        ]),
        "linalg" => Some(&["Matrix", "transpose", "mat_mul", "det", "inv", "rref"]),
        "poly" => Some(&["poly_eval", "lagrange_interp", "ntt", "intt", "NTT_trace"]),
        "dist" => Some(&[
            "uniform",
            "bernoulli",
            "cbd",
            "discrete_gauss",
            "laplace",
            "choose",
            "tvd",
            "shannon_entropy",
            "entropy",
            "min_entropy",
            "hist",
        ]),
        "crypto" => Some(&[
            "SHA256",
            "SHA3_256",
            "HMAC_SHA256",
            "BLAKE3",
            "Poseidon2",
            "SHA256_trace",
            "AES128_trace",
            "ChaCha20_trace",
            "NTT_trace",
            "AES128",
            "AES256",
            "AES_GCM",
            "AES256_GCM",
            "ChaCha20_Poly1305",
            "AES_CMAC",
            "AES_CFB",
            "AES_OFB",
            "AES_CTR",
            "ChaCha20",
            "MLKEM",
            "MLDSA",
            "Kyber",
            "Dilithium",
            "Shamir",
            "ElGamal",
            "Rabin",
            "GoldwasserMicali",
            "Paillier",
            "goldreich_levin_bit",
            "ZKP",
            "SPECK",
            "Ascon",
            "RandomOracle",
            "merkle_root",
            "Ed25519",
            "ECDSA",
            "Schnorr",
            "HKDF",
            "PRF",
            "PRP",
            "PRG",
        ]),
        "pk" => Some(&[
            "RSA_OAEP",
            "RSA_PSS",
            "ElGamal",
            "Paillier",
            "Rabin",
            "GoldwasserMicali",
            "MLKEM",
            "Ed25519",
            "ECDSA",
            "Schnorr",
            "BLS",
        ]),
        "ec" => Some(&[
            "P256",
            "P384",
            "Ristretto255",
            "BLS12_381",
            "batch_ec_mul",
            "Curve25519",
            "Ed25519",
            "Secp256k1",
            "BN254",
        ]),
        "hash" => Some(&[
            "SHA256",
            "SHA3_256",
            "HMAC_SHA256",
            "BLAKE3",
            "Poseidon2",
            "SHA512",
            "SHAKE128",
            "SHAKE256",
            "HKDF",
        ]),
        "zk" => Some(&[
            "SigmaBullets",
            "ZKP",
            "PLONK",
            "Groth16",
            "Bulletproofs",
            "Schnorr",
            "Pedersen",
            "STARK",
            "Halo2",
        ]),
        "adv" => Some(&[
            "TraitorTracing",
            "BroadcastEnc",
            "IPFE",
            "ABE",
            "PuncturedPRF",
            "iO",
            "VDF",
            "TLP",
            "LatticeTLP",
            "PQ_TLP",
            "FROST",
            "AdaptorSig",
            "PathORAM",
        ]),
        "proto" => Some(&["PSI", "PSI_CA", "PSI_SUM", "OT", "NSL", "TLS13"]),
        "lattice" => Some(&[
            "Lattice",
            "from_generating_set",
            "q_ary_perp",
            "q_ary_image",
            "ntru",
            "knapsack",
            "kannan",
            "hnp",
        ]),
        "classical" => Some(&[
            "Caesar",
            "Vigenere",
            "Affine",
            "Substitution",
            "Hill",
            "OTP",
            "RailFence",
        ]),
        "legacy" => Some(&[
            "DES",
            "DoubleDES",
            "TripleDES",
            "CBC_MAC",
            "RC4",
            "MD5",
            "SHA1",
            "CRC32",
            "AES_ECB",
            "AES_CBC_NoMAC",
            "TextbookRSA",
        ]),
        "io" => Some(&["read_json", "read_csv", "read_hex_lines"]),
        "oracle" => Some(&[
            "ROM",
            "QROM",
            "RandomOracle",
            "AGM",
            "GGM",
            "IdealCipher",
            "PermOracle",
        ]),
        "notions" => Some(&[
            "IND_CPA",
            "IND_CCA",
            "IND_CCA2",
            "OW_CPA",
            "EUF_CMA",
            "sUF_CMA",
            "SUF_CMA",
            "PRF",
            "PRP",
            "SPRP",
            "CR",
            "CRHF",
            "KEM_IND_CPA",
            "KEM_IND_CCA",
            "Hiding",
            "Binding",
            "ZK",
            "HVZK",
            "Soundness",
            "KnowledgeSoundness",
        ]),
        "assump" => Some(&[
            "DDH",
            "CDH",
            "DLOG",
            "ECDLP",
            "DBDH",
            "BDH",
            "SXDH",
            "IND_CPA",
            "IND_CCA",
            "IND_CCA2",
            "EUF_CMA",
            "SUF_CMA",
            "PRF",
            "PRP",
            "PRG",
            "PRG_Sec",
            "PuncturedPRF_Sec",
            "CRHF",
            "OWF",
            "OWP",
            "RSA",
            "Factoring",
            "DCR",
            "QR",
            "LWE",
            "MLWE",
            "RLWE",
            "SIS",
            "MSIS",
            "NTRU",
            "NTCF",
            "NTCF_HardcoreBit",
            "NoCloning",
            "CosetMonogamy",
            "HiddenSubspace",
            "TsirelsonCHSH",
            "CHSH",
            "AdaptiveRoot",
            "LowOrder",
            "RSW",
            "iO",
            "iO_Security",
            "ZK",
            "KS",
            "Soundness",
            "KnowledgeSoundness",
            "AEAD",
            "INT_CTXT",
            "INT_PTXT",
            "ROM",
            "QROM",
            "AGM",
            "GGM",
            "GapDH",
            "OMDL",
            "StrongRSA",
            "LWR",
            "LPN",
        ]),
        _ => None,
    }
}

/// Complete set of standard library prelude identifiers installed in `proofoven-eval`
/// plus Layer-0 self-hosted helpers and built-in language/quantum/proof primitives.
const PRELUDE_BUILTINS: &[&str] = &[
    // Root namespaces & sentinels
    "std",
    "io",
    "X",
    "None",
    "Curve",
    "Alpha26",
    "Hex",
    "Utf8",
    // Text/bytes
    "to_bytes_be",
    "to_bytes_le",
    "from_bytes_be",
    "from_bytes_le",
    "to_bits",
    "from_bits",
    "chunks",
    "reshape",
    "flatten",
    "rotl",
    "rotr",
    "pad_pkcs7",
    "unpad_pkcs7",
    "pad_10star",
    "transcript_encode",
    "xor_bytes",
    "__bit_slice",
    "reversed",
    // Math, linalg, poly, collections
    "crt",
    "egcd",
    "mod_inv",
    "mod_pow",
    "is_prime",
    "gcd",
    "lcm",
    "totient",
    "is_primitive_root",
    "find_generator",
    "sum",
    "prod",
    "zip",
    "len",
    "map",
    "map2d",
    "map_deep",
    "filter",
    "fold",
    "range",
    "abs",
    "min",
    "max",
    "GF",
    "Z",
    "Matrix",
    "gf_mul",
    "transpose",
    "mat_mul",
    "det",
    "inv",
    "rref",
    "poly_eval",
    "lagrange_interp",
    "ntt",
    "intt",
    "batch_ec_mul",
    "push",
    "append",
    "reverse",
    "sort",
    "keys",
    "values",
    "str",
    "int",
    "float",
    "bytes",
    "bits",
    "set",
    "list",
    "diff",
    "set_diff",
    "is_subset",
    "is_superset",
    "sym_diff",
    "empty_set",
    "Lattice",
    // Distributions
    "uniform",
    "bernoulli",
    "cbd",
    "discrete_gauss",
    "laplace",
    "choose",
    "tvd",
    "shannon_entropy",
    "entropy",
    "min_entropy",
    "hist",
    // Crypto primitives & namespaces
    "SHA256",
    "SHA3_256",
    "HMAC_SHA256",
    "BLAKE3",
    "Poseidon2",
    "RandomOracle",
    "ROM",
    "QROM",
    "AGM",
    "GGM",
    "SHA256_trace",
    "AES128_trace",
    "ChaCha20_trace",
    "NTT_trace",
    "AES128",
    "AES256",
    "AES_GCM",
    "ChaCha20_Poly1305",
    "AES_CMAC",
    "AES_CFB",
    "AES_OFB",
    "AES_CTR",
    "ChaCha20",
    "MLKEM",
    "P256",
    "P384",
    "Ristretto255",
    "BLS12_381",
    "PrimeOrderGroup",
    "Shamir",
    "ElGamal",
    "Rabin",
    "GoldwasserMicali",
    "Paillier",
    "merkle_root",
    "goldreich_levin_bit",
    "ZKP",
    "SigmaBullets",
    "RSA_OAEP",
    "RSA_PSS",
    "SPECK",
    "Ascon",
    "pairing",
    // Type / Domain descriptors
    "Z_26",
    "Z_q",
    "Z_p",
    "Z_N",
    "Z_n",
    "Z_m",
    "F_p",
    "F_q",
    "F_2",
    "Byte",
    "Bytes",
    "Bits",
    "Word",
    "Set",
    "Elem",
    "Nat",
    "Int",
    "Bool",
    "Str",
    "Float",
    "Unit",
    // Built-in statement/expr helpers
    "abort",
    "assert",
    "print",
    "log",
    "ct_select",
    "declassify",
    "secret",
    "public",
    "self",
    "Self",
    "_",
    "Some",
    "Ok",
    "Err",
    // Quantum & linear resource primitives
    "qalloc",
    "QReg",
    "Qubit",
    "Note",
    "measure",
    "discard",
    "CNOT",
    "CX",
    "CZ",
    "SWAP",
    "Toffoli",
    "CCX",
    "H",
    "Y",
    "S",
    "T",
    "Rx",
    "Ry",
    "Rz",
    "Phase",
    "Bell",
    "GHZ",
    "ket0",
    "ket1",
    // Common proof/collection helpers
    "Real",
    "Ideal",
    "Sim",
    "Adv",
    "Negl",
    "negl",
    "Pr",
    "bit_len",
    "bitlen",
    "popcount",
    "tail",
    "rest",
    "init",
    "pop",
    "drop",
    "skip",
    "size",
    "card",
    "enumerate",
    "any",
    "all",
    "pow",
    "sqrt",
    "log2",
    "ceil",
    "floor",
    "round",
    // Layer-0 self-hosted stdlib helpers (`compiler/crates/proofoven-eval/stdlib/*.oven`)
    "__l0_rand_bytes",
    "__l0_fail",
    "__l0_zero_bytes",
    "__l0_to_bytes",
    "__l0_to_bytes_compact",
    "__l0_bit_len",
    "__l0_bigint_be",
    "__l0_set_byte",
    "__l0_ct_eq_bytes",
    "__l0_ec_is_point",
    "__l0_ec_curve",
    "__l0_ec_bytes",
    "__l0_ec_batch_mul_base",
    "__l0_seq_square",
    "__l0_wesolowski_pi",
    "__l0_encode_typed_msg",
    "__l0_decode_typed_msg",
    "__l0_is_unit",
    "__l0_is_bool",
    "__l0_is_map",
    "__l0_is_list",
    "__l0_has_key",
    "__l0_empty_map",
    "__l0_map_get",
    "__l0_map_set",
    "__l0_sort_unique_ints",
    "__l0_try_sort_unique_ints",
    "__l0_unpack_adaptor_presig",
    "__l0_unpack_schnorr_sig",
    "__l0_is_str",
    "__l0_is_bytes",
    "__l0_is_tuple",
    "__l0_str_to_bytes",
    "__l0_bytes_to_str",
    "__l0_str_chars",
    "__l0_join_str",
    "__l0_value_key_string",
    "__l0_values_equal",
    "__l0_list_set",
    "__l0_map_entries",
    "__l0_try_parse_int",
    "__l0_to_bigint_le_bytes",
    "__l0_popcount_byte",
    "__l0_matrix_2x2_flat",
    "__l0_ec_ristretto_bsgs",
    "__l0_ec_batch_ipfe_enc",
    "__l0_ec_ristretto_msm",
    "__l0_ec_ed_encode",
    "__l0_ec_ed_decode_subgroup",
    "__l0_ec_hash_to_ristretto",
    "__l0_cache_get",
    "__l0_cache_set",
    "__l0_bls_multi_pairing",
    "__l0_bls_gt_bytes",
    "__l0_bls_is_g1",
    "__l0_bls_is_g2",
    "__l0_merkle_blake3_parallel",
    "__l0_des_block",
    "__l0_repeat_byte",
    "__l0_concat_bytes",
    "__l0_sha256_2",
    "__l0_ggm_chain",
    "__l0_lwe_seq_chain",
    "__l0_sw_pke_register_obf",
    "__l0_sw_pke_eval_obf",
];

fn check_imports_and_names(ir: &TypedIr, diags: &mut Vec<DiagnosticEnvelope>) {
    // 18a. Validate all `import std.*` statements across the file.
    validate_imports_in_decls(&ir.ast.items, diags);

    // 18b. At L1-L3 (not L0 sketches), check undefined identifier references in
    //      `Const`, `Fn`, `Test`, and `Property` declarations.
    if ir.level == Level::L0 {
        return;
    }

    let mut base_globals: BTreeSet<String> = PRELUDE_BUILTINS
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    collect_scope_declared_names(&ir.ast.items, &mut base_globals);
    check_names_in_scope(&ir.ast.items, &base_globals, diags);
}

fn validate_imports_in_decls(
    items: &[Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for item in items {
        match &item.node {
            TopDecl::Import(import_items) => {
                for imp in import_items {
                    validate_single_import(imp, item.span, diags);
                }
            }
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Algebra { body, .. } => {
                validate_imports_in_decls(body, diags);
            }
            TopDecl::Impl { .. } => {}
            _ => {}
        }
    }
}

fn validate_single_import(
    imp: &ImportItem,
    span: Span,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    if imp.path.first().map(String::as_str) != Some("std") {
        // Non-std file imports are resolved relative to workspace/search_dirs by proofoven-eval/cli.
        return;
    }

    let Some(ns) = imp.path.get(1).map(String::as_str) else {
        if !imp.group.is_empty() {
            for member in &imp.group {
                if !STD_NAMESPACES.contains(&member.as_str()) {
                    emit_import_not_found(
                        span,
                        format!("unknown standard library namespace `std.{member}`"),
                        closest_match_in_slice(member, STD_NAMESPACES),
                        "std",
                        diags,
                    );
                }
            }
        }
        return;
    };

    let Some(members) = std_namespace_members(ns) else {
        emit_import_not_found(
            span,
            format!("unknown standard library namespace `std.{ns}`"),
            closest_match_in_slice(ns, STD_NAMESPACES),
            "std",
            diags,
        );
        return;
    };

    if !imp.group.is_empty() {
        if imp.path.len() == 2 {
            for member in &imp.group {
                if !members.contains(&member.as_str()) {
                    emit_import_not_found(
                        span,
                        format!("symbol `{member}` not found in `std.{ns}`"),
                        closest_match_in_slice(member, members),
                        &format!("std.{ns}"),
                        diags,
                    );
                } else {
                    let full = format!("std.{ns}.{member}");
                    emit_import_deprecated_alias_warning(&full, span, diags);
                }
            }
        } else if let Some(sub) = imp.path.get(2).map(String::as_str) {
            if !members.contains(&sub) {
                emit_import_not_found(
                    span,
                    format!("symbol `{sub}` not found in `std.{ns}`"),
                    closest_match_in_slice(sub, members),
                    &format!("std.{ns}"),
                    diags,
                );
            } else {
                let full = format!("std.{ns}.{sub}");
                emit_import_deprecated_alias_warning(&full, span, diags);
            }
        }
    } else if let Some(member) = imp.path.get(2).map(String::as_str) {
        if !members.contains(&member) {
            emit_import_not_found(
                span,
                format!("symbol `{member}` not found in `std.{ns}`"),
                closest_match_in_slice(member, members),
                &format!("std.{ns}"),
                diags,
            );
        } else {
            let full = format!("std.{ns}.{member}");
            emit_import_deprecated_alias_warning(&full, span, diags);
        }
    } else {
        emit_import_deprecated_alias_warning(&imp.path.join("."), span, diags);
    }
}

fn emit_import_deprecated_alias_warning(
    full: &str,
    span: Span,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let Some(alias) = crate::stdlib_api::lookup_alias(full).filter(|a| a.deprecated) else {
        return;
    };
    diags.push(
        DiagnosticEnvelope::warning(
            "W_DEPRECATED_ATTR",
            span,
            format!(
                "deprecated stdlib alias `{}` (use `{}`); this alias will be removed in a future release",
                alias.alias, alias.canonical
            ),
        )
        .with_repair(format!(
            "Replace `{}` with `{}`.",
            alias.alias, alias.canonical
        )),
    );
}

fn emit_import_not_found(
    span: Span,
    base_msg: String,
    suggestion: Option<&str>,
    prefix: &str,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let msg = match suggestion {
        Some(sug) => format!("{base_msg} (did you mean `{prefix}.{sug}`?)"),
        None => base_msg,
    };
    let mut d = DiagnosticEnvelope::error("E_IMPORT_NOT_FOUND", OvenVerdict::Raw, span, msg)
        .with_cause(BurnCause::SyntaxOrTypeError);
    if let Some(sug) = suggestion {
        d = d.with_repair(format!("Replace with `{prefix}.{sug}`."));
    } else {
        d = d.with_repair("Check the `std.*` module path and member names against the standard library reference.");
    }
    diags.push(d);
}

fn collect_scope_declared_names(items: &[Spanned<TopDecl>], out: &mut BTreeSet<String>) {
    for item in items {
        match &item.node {
            TopDecl::Import(import_items) => {
                for imp in import_items {
                    if let Some(alias) = &imp.alias {
                        out.insert(alias.clone());
                    } else if !imp.group.is_empty() {
                        for g in &imp.group {
                            out.insert(g.clone());
                        }
                    } else if let Some(last) = imp.path.last() {
                        out.insert(last.clone());
                    }
                }
            }
            TopDecl::Module { name, .. } => {
                // Step 0 / DCL-07: keep module members scoped to the module; do not leak into outer scope.
                out.insert(name.clone());
            }
            TopDecl::Scheme { name, .. } => {
                // Step 0: keep scheme members scoped to the scheme; do not leak into outer scope.
                out.insert(name.clone());
            }
            TopDecl::Algebra { name, body, .. } => {
                out.insert(name.clone());
                collect_scope_declared_names(body, out);
            }
            TopDecl::Impl { .. } => {
                // D1: do not register `impl` body items into scope.
            }
            TopDecl::SecParam { name, .. }
            | TopDecl::Const { name, .. }
            | TopDecl::TypeAlias { name, .. }
            | TopDecl::Struct { name, .. }
            | TopDecl::SBox { name, .. }
            | TopDecl::Stub { name, .. }
            | TopDecl::Oracle { name, .. }
            | TopDecl::Assumption { name, .. }
            | TopDecl::Reduction { name, .. }
            | TopDecl::Protocol { name, .. }
            | TopDecl::ZkTx { name, .. }
            | TopDecl::Game { name, .. }
            | TopDecl::Simulator { name, .. }
            | TopDecl::Scenario { name, .. }
            | TopDecl::Detector { name, .. }
            | TopDecl::Fn { name, .. }
            | TopDecl::Sketch { name, .. }
            | TopDecl::Lemma { name, .. }
            | TopDecl::Theorem { name, .. } => {
                out.insert(name.clone());
            }
            TopDecl::AttackModel { name, body, .. } => {
                out.insert(name.clone());
                // Register symbolic primitive names declared in `forbid = [...]`
                // so custom attack-model plugin specs can reference them without E_NAME_UNDEFINED.
                for st in body {
                    if let Stmt::Assign {
                        pattern: Pattern::Ident(lhs),
                        value,
                        ..
                    } = &st.node
                    {
                        if lhs == "forbid" {
                            if let Expr::List(items) = &value.node {
                                for e in items {
                                    if let Expr::Str(sym) = &e.node {
                                        out.insert(sym.clone());
                                    }
                                }
                            }
                        }
                    }
                }
            }
            TopDecl::Enum { name, variants, .. } => {
                out.insert(name.clone());
                for (vname, _) in variants {
                    out.insert(vname.clone());
                }
            }
            TopDecl::Functionality { name, body, .. } => {
                out.insert(name.clone());
                // Register message constructor tags used inside on input / deliver (mirrors eval.rs)
                for ps in body {
                    if let ProtoStmt::OnHandler {
                        args, body: hbody, ..
                    } = &ps.node
                    {
                        for a in args {
                            if let Expr::Call { callee, .. } = &a.node {
                                if let Expr::Ident(cname) = &callee.node {
                                    out.insert(cname.clone());
                                }
                            }
                        }
                        for st in hbody {
                            if let Stmt::Deliver { msg, .. } = &st.node {
                                if let Expr::Call { callee, .. } = &msg.node {
                                    if let Expr::Ident(cname) = &callee.node {
                                        out.insert(cname.clone());
                                    }
                                }
                            }
                        }
                    }
                }
            }
            TopDecl::SchemeAlias { name, .. } => {
                out.insert(name.clone());
            }
            TopDecl::Stmt(stmt) => {
                collect_top_stmt_bindings(stmt, out);
            }
            TopDecl::Level(_)
            | TopDecl::Test { .. }
            | TopDecl::Property { .. }
            | TopDecl::Bench { .. }
            | TopDecl::Refine { .. } => {}
        }
    }
}

fn collect_top_stmt_bindings(stmt: &Stmt, out: &mut BTreeSet<String>) {
    match stmt {
        Stmt::Assign { pattern, .. }
        | Stmt::Sample { pattern, .. }
        | Stmt::Recv { pattern, .. } => {
            collect_pattern_bound_names(pattern, out);
        }
        Stmt::For { var, body, .. } => {
            collect_pattern_bound_names(var, out);
            for s in body {
                collect_top_stmt_bindings(&s.node, out);
            }
        }
        Stmt::If {
            then_branch,
            else_branch,
            ..
        } => {
            for s in then_branch {
                collect_top_stmt_bindings(&s.node, out);
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    collect_top_stmt_bindings(&s.node, out);
                }
            }
        }
        Stmt::While { body, .. } | Stmt::Loop { body } => {
            for s in body {
                collect_top_stmt_bindings(&s.node, out);
            }
        }
        Stmt::Match { arms, .. } => {
            for (pat, body) in arms {
                collect_pattern_bound_names(pat, out);
                for s in body {
                    collect_top_stmt_bindings(&s.node, out);
                }
            }
        }
        _ => {}
    }
}

fn collect_pattern_bound_names(pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Ident(name) if name != "_" => {
            out.insert(name.clone());
        }
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                collect_pattern_bound_names(p, out);
            }
        }
        Pattern::Wildcard | Pattern::Literal(_) | Pattern::Index { .. } | Pattern::Field { .. } => {
        }
        _ => {}
    }
}

fn check_names_in_scope(
    items: &[Spanned<TopDecl>],
    globals: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut top_stmt_locals = BTreeSet::new();
    for item in items {
        match &item.node {
            TopDecl::Module { params, body, .. }
            | TopDecl::Scheme { params, body, .. }
            | TopDecl::Algebra { params, body, .. } => {
                let mut child_globals = globals.clone();
                let empty_locals = BTreeSet::new();
                for p in params {
                    if let Some(def) = &p.default {
                        check_names_in_expr(&def.node, def.span, &child_globals, &empty_locals, diags);
                    }
                    child_globals.insert(p.name.clone());
                }
                collect_scope_declared_names(body, &mut child_globals);
                check_names_in_scope(body, &child_globals, diags);
            }
            TopDecl::Impl { .. } => {
                // D1: do not name-check or register `impl` bodies.
            }
            TopDecl::Const { value, .. } => {
                let empty_locals = BTreeSet::new();
                check_names_in_expr(&value.node, value.span, globals, &empty_locals, diags);
            }
            TopDecl::SchemeAlias { value, .. } => {
                let empty_locals = BTreeSet::new();
                if let Expr::Unary {
                    op: UnaryOp::Inv,
                    expr: inner,
                } = &value.node
                {
                    // Preserve E_NAME_UNDEFINED for undefined sibling aliases
                    // (`decrypt = missing_encrypt^-1`).
                    check_names_in_expr(&inner.node, inner.span, globals, &empty_locals, diags);
                } else {
                    check_names_in_expr(&value.node, value.span, globals, &empty_locals, diags);
                }
            }
            TopDecl::Fn { params, body, .. } => {
                let mut locals = BTreeSet::new();
                for p in params {
                    if let Some(def) = &p.default {
                        check_names_in_expr(&def.node, def.span, globals, &locals, diags);
                    }
                    locals.insert(p.name.clone());
                }
                check_names_in_stmts(body, globals, &mut locals, diags);
            }
            TopDecl::Reduction {
                params,
                assumption,
                methods,
                ..
            } => {
                if !methods.is_empty() {
                    let mut red_globals = globals.clone();
                    let empty_locals = BTreeSet::new();
                    for p in params {
                        if let Some(def) = &p.default {
                            check_names_in_expr(&def.node, def.span, &red_globals, &empty_locals, diags);
                        }
                        red_globals.insert(p.name.clone());
                    }
                    if let Some(a) = assumption {
                        check_names_in_expr(&a.node, a.span, &red_globals, &empty_locals, diags);
                    }
                    collect_scope_declared_names(methods, &mut red_globals);
                    for m in methods {
                        if let TopDecl::Fn {
                            params: mparams,
                            body: mbody,
                            ..
                        } = &m.node
                        {
                            let mut locals = BTreeSet::new();
                            for mp in mparams {
                                if let Some(def) = &mp.default {
                                    check_names_in_expr(&def.node, def.span, &red_globals, &locals, diags);
                                }
                                locals.insert(mp.name.clone());
                            }
                            check_names_in_stmts(mbody, &red_globals, &mut locals, diags);
                        }
                    }
                }
            }
            TopDecl::ZkTx {
                public_params,
                private_params,
                state,
                requires,
                ..
            } => {
                let mut locals = BTreeSet::new();
                for p in public_params.iter().chain(private_params.iter()) {
                    if let Some(def) = &p.default {
                        check_names_in_expr(&def.node, def.span, globals, &locals, diags);
                    }
                    locals.insert(p.name.clone());
                }
                for (sname, e) in state {
                    check_names_in_expr(&e.node, e.span, globals, &locals, diags);
                    locals.insert(sname.clone());
                }
                for req in requires {
                    if let Stmt::Expr(expr) = &req.node {
                        check_names_in_expr(&expr.node, expr.span, globals, &locals, diags);
                    }
                }
            }
            TopDecl::Test { body, .. } | TopDecl::Property { body, .. } | TopDecl::Bench { body, .. } => {
                let mut locals = BTreeSet::new();
                check_names_in_stmts(body, globals, &mut locals, diags);
            }
            TopDecl::Scenario { steps, .. } => {
                let mut locals = BTreeSet::new();
                check_names_in_stmts(steps, globals, &mut locals, diags);
            }
            TopDecl::Functionality {
                params,
                parties,
                state,
                body,
                cohorts,
                ..
            } => {
                let mut func_locals = BTreeSet::new();
                for p in params {
                    if let Some(def) = &p.default {
                        check_names_in_expr(&def.node, def.span, globals, &func_locals, diags);
                    }
                    func_locals.insert(p.name.clone());
                }
                for p in parties {
                    func_locals.insert(p.clone());
                }
                for c in cohorts {
                    func_locals.insert(c.node.name.clone());
                }
                for (sname, expr) in state {
                    check_names_in_expr(&expr.node, expr.span, globals, &func_locals, diags);
                    func_locals.insert(sname.clone());
                }
                for ps in body {
                    match &ps.node {
                        ProtoStmt::State(inits) => {
                            for (sname, expr) in inits {
                                check_names_in_expr(&expr.node, expr.span, globals, &func_locals, diags);
                                func_locals.insert(sname.clone());
                            }
                        }
                        ProtoStmt::OnHandler { args, body: hbody, .. } => {
                            let mut hloc = func_locals.clone();
                            for a in args {
                                collect_handler_arg_bindings(&a.node, &mut hloc);
                            }
                            check_leak_and_output_names_in_stmts(
                                hbody,
                                globals,
                                &mut hloc,
                                true,
                                diags,
                            );
                        }
                        _ => {}
                    }
                }
            }
            TopDecl::Protocol {
                params,
                parties,
                oracles,
                body,
                cohorts,
                ..
            } => {
                let mut proto_locals = BTreeSet::new();
                for p in params {
                    if let Some(def) = &p.default {
                        check_names_in_expr(&def.node, def.span, globals, &proto_locals, diags);
                    }
                    proto_locals.insert(p.name.clone());
                }
                for p in parties {
                    proto_locals.insert(p.clone());
                }
                for (oname, _) in oracles {
                    proto_locals.insert(oname.clone());
                }
                for c in cohorts {
                    proto_locals.insert(c.node.name.clone());
                }
                let mut party_locals: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
                check_protocol_names(
                    body,
                    globals,
                    &mut proto_locals,
                    &mut party_locals,
                    diags,
                );
            }
            TopDecl::Stmt(stmt) => {
                check_names_in_stmt(stmt, item.span, globals, &mut top_stmt_locals, diags);
            }
            _ => {}
        }
    }
}

fn collect_handler_arg_bindings(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(name) if name != "_" => {
            out.insert(name.clone());
        }
        Expr::Call { args, .. } => {
            for a in args {
                collect_handler_arg_bindings(&a.value.node, out);
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_handler_arg_bindings(&x.node, out);
            }
        }
        _ => {}
    }
}

fn check_output_expr_names(
    expr: &Expr,
    span: Span,
    globals: &BTreeSet<String>,
    locals: &BTreeSet<String>,
    allow_implicit_call_args: bool,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match expr {
        Expr::Call { callee, using, args } => {
            let is_upper_ident = matches!(
                &callee.node,
                Expr::Ident(name) if name.chars().next().is_some_and(|c| c.is_ascii_uppercase())
            );
            let is_declared_upper = matches!(
                &callee.node,
                Expr::Ident(name)
                    if is_upper_ident && PRELUDE_BUILTINS.contains(&name.as_str())
            );
            let is_ctor_tag = is_upper_ident && !is_declared_upper;
            if !is_ctor_tag {
                check_names_in_expr(&callee.node, callee.span, globals, locals, diags);
            }
            for (_, v) in using {
                check_names_in_expr(&v.node, v.span, globals, locals, diags);
            }
            if is_ctor_tag {
                for a in args {
                    check_output_expr_names(
                        &a.value.node,
                        a.value.span,
                        globals,
                        locals,
                        allow_implicit_call_args,
                        diags,
                    );
                }
            } else if !allow_implicit_call_args || matches!(&callee.node, Expr::Ident(_)) {
                // Kimi:RT-5-7: always name-check arguments of declared/direct calls in `output`
                // (including uppercase builtins like `SHA256`), while preserving implicit party-key
                // tolerance for protocol method calls nested inside symbolic constructors (e.g.
                // `output RoundCard(r, enc.combine_dlog_small(sk_l, d_r, m_max))`).
                for a in args {
                    check_names_in_expr(&a.value.node, a.value.span, globals, locals, diags);
                }
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                check_output_expr_names(&x.node, x.span, globals, locals, allow_implicit_call_args, diags);
            }
        }
        Expr::Ident(name)
            if allow_implicit_call_args
                && name.chars().next().is_some_and(|c| c.is_ascii_uppercase()) =>
        {
            // Nullary protocol message tag (e.g. `output Accept`).
        }
        _ => check_names_in_expr(expr, span, globals, locals, diags),
    }
}

fn check_leak_and_output_names_in_stmts(
    stmts: &[Spanned<Stmt>],
    globals: &BTreeSet<String>,
    locals: &mut BTreeSet<String>,
    check_leak: bool,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, .. }
            | Stmt::Sample { pattern, .. }
            | Stmt::Recv { pattern, .. } => {
                collect_pattern_bound_names(pattern, locals);
            }
            Stmt::Output(e) => {
                check_output_expr_names(&e.node, e.span, globals, locals, !check_leak, diags);
            }
            Stmt::Leak(args) if check_leak => {
                for a in args {
                    check_names_in_expr(&a.value.node, a.value.span, globals, locals, diags);
                }
            }
            Stmt::For { var, body, .. } => {
                let mut inner = locals.clone();
                collect_pattern_bound_names(var, &mut inner);
                check_leak_and_output_names_in_stmts(body, globals, &mut inner, check_leak, diags);
                locals.extend(inner);
            }
            Stmt::While { body, .. } | Stmt::Loop { body } => {
                check_leak_and_output_names_in_stmts(body, globals, locals, check_leak, diags);
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                let mut tloc = locals.clone();
                check_leak_and_output_names_in_stmts(then_branch, globals, &mut tloc, check_leak, diags);
                let mut eloc = locals.clone();
                if let Some(eb) = else_branch {
                    check_leak_and_output_names_in_stmts(eb, globals, &mut eloc, check_leak, diags);
                }
                locals.extend(tloc);
                locals.extend(eloc);
            }
            Stmt::Match { arms, .. } => {
                let mut merged = locals.clone();
                for (pat, body) in arms {
                    let mut aloc = locals.clone();
                    collect_pattern_bound_names(pat, &mut aloc);
                    check_leak_and_output_names_in_stmts(body, globals, &mut aloc, check_leak, diags);
                    merged.extend(aloc);
                }
                *locals = merged;
            }
            _ => {}
        }
    }
}

fn check_protocol_names(
    body: &[Spanned<ProtoStmt>],
    globals: &BTreeSet<String>,
    proto_locals: &mut BTreeSet<String>,
    party_locals: &mut BTreeMap<String, BTreeSet<String>>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for ps in body {
        match &ps.node {
            ProtoStmt::State(inits) => {
                for (sname, expr) in inits {
                    check_names_in_expr(&expr.node, expr.span, globals, proto_locals, diags);
                    proto_locals.insert(sname.clone());
                }
            }
            ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                check_protocol_names(body, globals, proto_locals, party_locals, diags);
            }
            ProtoStmt::LoopRound { var, body, .. } => {
                let inserted = proto_locals.insert(var.clone());
                check_protocol_names(body, globals, proto_locals, party_locals, diags);
                if inserted {
                    proto_locals.remove(var);
                }
            }
            ProtoStmt::SendArrow { to, msg, .. } => {
                let mut idents = BTreeSet::new();
                collect_expr_idents(&msg.node, &mut idents);
                let entry = party_locals.entry(to.clone()).or_default();
                entry.extend(idents);
            }
            ProtoStmt::PartyBlock { party, body } => {
                let mut combined = proto_locals.clone();
                if let Some(existing) = party_locals.get(party) {
                    combined.extend(existing.iter().cloned());
                }
                check_leak_and_output_names_in_stmts(body, globals, &mut combined, false, diags);
                let entry = party_locals.entry(party.clone()).or_default();
                for name in combined {
                    if !proto_locals.contains(&name) {
                        entry.insert(name);
                    }
                }
            }
            ProtoStmt::OnHandler { args, body, .. } => {
                let mut hloc = proto_locals.clone();
                for a in args {
                    collect_handler_arg_bindings(&a.node, &mut hloc);
                }
                check_leak_and_output_names_in_stmts(body, globals, &mut hloc, false, diags);
            }
            ProtoStmt::Stmt(st) => match st {
                Stmt::Assign { pattern, .. }
                | Stmt::Sample { pattern, .. }
                | Stmt::Recv { pattern, .. } => {
                    collect_pattern_bound_names(pattern, proto_locals);
                }
                Stmt::Output(e) => {
                    check_output_expr_names(&e.node, e.span, globals, proto_locals, true, diags);
                }
                Stmt::Expr(e) if matches!(&e.node, Expr::Ident(s) if s == "realizes") => {
                    // Kimi:RT-5-9: reject misplaced `realizes ...` inside protocol bodies.
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_SYN_UNEXPECTED_TOKEN",
                            OvenVerdict::Raw,
                            ps.span,
                            "`realizes` requires a functionality name and belongs in the protocol header",
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(
                            "Move `realizes <FunctionalityName>` into the `protocol` header before `:`.",
                        ),
                    );
                }
                _ => {}
            },
        }
    }
}

fn check_names_in_stmts(
    stmts: &[Spanned<Stmt>],
    globals: &BTreeSet<String>,
    locals: &mut BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for s in stmts {
        check_names_in_stmt(&s.node, s.span, globals, locals, diags);
    }
}

fn check_names_in_stmt(
    stmt: &Stmt,
    span: Span,
    globals: &BTreeSet<String>,
    locals: &mut BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match stmt {
        Stmt::Assign { pattern, value, .. } => {
            check_names_in_expr(&value.node, value.span, globals, locals, diags);
            check_names_in_assign_target(pattern, span, globals, locals, diags);
            collect_pattern_bound_names(pattern, locals);
        }
        Stmt::Sample { pattern, dist } => {
            check_names_in_expr(&dist.node, dist.span, globals, locals, diags);
            check_names_in_assign_target(pattern, span, globals, locals, diags);
            collect_pattern_bound_names(pattern, locals);
        }
        Stmt::Recv {
            pattern, source, ..
        } => {
            check_names_in_expr(&source.node, source.span, globals, locals, diags);
            check_names_in_assign_target(pattern, span, globals, locals, diags);
            collect_pattern_bound_names(pattern, locals);
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            check_names_in_expr(&cond.node, cond.span, globals, locals, diags);
        }
        Stmt::Print(xs) | Stmt::Log(xs) => {
            for x in xs {
                check_names_in_expr(&x.node, x.span, globals, locals, diags);
            }
        }
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
            check_names_in_expr(&e.node, e.span, globals, locals, diags);
        }
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            check_names_in_expr(&msg.node, msg.span, globals, locals, diags);
        }
        Stmt::Leak(args) | Stmt::Plot { args } => {
            for a in args {
                check_names_in_expr(&a.value.node, a.value.span, globals, locals, diags);
            }
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
            check_names_in_expr(&e.node, e.span, globals, locals, diags);
        }
        Stmt::For { var, iter, body } => {
            check_names_in_expr(&iter.node, iter.span, globals, locals, diags);
            collect_pattern_bound_names(var, locals);
            check_names_in_stmts(body, globals, locals, diags);
        }
        Stmt::While {
            cond,
            expected_iters,
            body,
        } => {
            check_names_in_expr(&cond.node, cond.span, globals, locals, diags);
            if let Some(ei) = expected_iters {
                check_names_in_expr(&ei.node, ei.span, globals, locals, diags);
            }
            check_names_in_stmts(body, globals, locals, diags);
        }
        Stmt::Loop { body } => {
            check_names_in_stmts(body, globals, locals, diags);
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            check_names_in_expr(&cond.node, cond.span, globals, locals, diags);
            let mut then_locals = locals.clone();
            check_names_in_stmts(then_branch, globals, &mut then_locals, diags);
            let mut else_locals = locals.clone();
            if let Some(eb) = else_branch {
                check_names_in_stmts(eb, globals, &mut else_locals, diags);
            }
            // ProofOven uses Python-like function-level variable lifetimes across branches.
            locals.extend(then_locals);
            locals.extend(else_locals);
        }
        Stmt::Match { scrutinee, arms } => {
            check_names_in_expr(&scrutinee.node, scrutinee.span, globals, locals, diags);
            let mut merged = locals.clone();
            for (pat, body) in arms {
                let mut arm_locals = locals.clone();
                check_names_in_match_pattern(pat, globals, &arm_locals, diags);
                collect_pattern_bound_names(pat, &mut arm_locals);
                check_names_in_stmts(body, globals, &mut arm_locals, diags);
                merged.extend(arm_locals);
            }
            *locals = merged;
        }
        Stmt::StepRound { round } => {
            check_names_in_expr(&round.node, round.span, globals, locals, diags);
        }
        Stmt::Time { expr, iters, .. } => {
            check_names_in_expr(&expr.node, expr.span, globals, locals, diags);
            if let Some(it) = iters {
                check_names_in_expr(&it.node, it.span, globals, locals, diags);
            }
        }
        Stmt::BigO { target, vary } => {
            check_names_in_expr(&target.node, target.span, globals, locals, diags);
            for (_, v) in vary {
                check_names_in_expr(&v.node, v.span, globals, locals, diags);
            }
        }
        Stmt::Return(None) | Stmt::Break(None) | Stmt::Continue | Stmt::Abort(_) => {}
    }
}

fn check_names_in_assign_target(
    pat: &Pattern,
    span: Span,
    globals: &BTreeSet<String>,
    locals: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match pat {
        Pattern::Index { base, index } => {
            check_ident_in_scope(base, span, globals, locals, diags);
            check_names_in_expr(&index.node, index.span, globals, locals, diags);
        }
        Pattern::Field { base, .. } => {
            check_ident_in_scope(base, span, globals, locals, diags);
        }
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                check_names_in_assign_target(p, span, globals, locals, diags);
            }
        }
        _ => {}
    }
}

fn check_names_in_match_pattern(
    pat: &Pattern,
    globals: &BTreeSet<String>,
    locals: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match pat {
        Pattern::Literal(e) => {
            check_names_in_expr(&e.node, e.span, globals, locals, diags);
        }
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                check_names_in_match_pattern(p, globals, locals, diags);
            }
        }
        _ => {}
    }
}

fn check_names_in_expr(
    expr: &Expr,
    span: Span,
    globals: &BTreeSet<String>,
    locals: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match expr {
        Expr::Ident(name) => {
            check_ident_in_scope(name, span, globals, locals, diags);
        }
        Expr::Unary {
            op: UnaryOp::Inv,
            expr: inner,
        } => {
            // Unknown function targets are diagnosed as E_INVERSE_NOT_FOUND by
            // the static inverse resolver, not as plain E_NAME_UNDEFINED.
            if !matches!(&inner.node, Expr::Ident(_) | Expr::Field { .. }) {
                check_names_in_expr(&inner.node, inner.span, globals, locals, diags);
            }
        }
        Expr::Unary { expr: inner, .. }
        | Expr::InlineSample(inner)
        | Expr::Card(inner)
        | Expr::Prob(inner) => {
            check_names_in_expr(&inner.node, inner.span, globals, locals, diags);
        }
        Expr::Binary { lhs, rhs, .. } => {
            check_names_in_expr(&lhs.node, lhs.span, globals, locals, diags);
            check_names_in_expr(&rhs.node, rhs.span, globals, locals, diags);
        }
        Expr::Call {
            callee,
            using,
            args,
        } => {
            check_names_in_expr(&callee.node, callee.span, globals, locals, diags);
            for (_, v) in using {
                check_names_in_expr(&v.node, v.span, globals, locals, diags);
            }
            for a in args {
                check_names_in_expr(&a.value.node, a.value.span, globals, locals, diags);
            }
        }
        Expr::Field { base, .. } => {
            check_names_in_expr(&base.node, base.span, globals, locals, diags);
        }
        Expr::Index { base, index } => {
            check_names_in_expr(&base.node, base.span, globals, locals, diags);
            check_names_in_expr(&index.node, index.span, globals, locals, diags);
        }
        Expr::Slice { base, start, end } => {
            check_names_in_expr(&base.node, base.span, globals, locals, diags);
            if let Some(s) = start {
                check_names_in_expr(&s.node, s.span, globals, locals, diags);
            }
            if let Some(e) = end {
                check_names_in_expr(&e.node, e.span, globals, locals, diags);
            }
        }
        Expr::Range { start, end, .. } => {
            check_names_in_expr(&start.node, start.span, globals, locals, diags);
            check_names_in_expr(&end.node, end.span, globals, locals, diags);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                check_names_in_expr(&x.node, x.span, globals, locals, diags);
            }
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                // Bare identifier map keys `{ key: val }` are treated as string keys by the evaluator.
                if !matches!(k.node, Expr::Ident(_)) {
                    check_names_in_expr(&k.node, k.span, globals, locals, diags);
                }
                check_names_in_expr(&v.node, v.span, globals, locals, diags);
            }
        }
        Expr::ListComp {
            elem,
            var,
            iter,
            filter,
        }
        | Expr::SetComp {
            elem,
            var,
            iter,
            filter,
        } => {
            check_names_in_expr(&iter.node, iter.span, globals, locals, diags);
            let mut inner_locals = locals.clone();
            collect_pattern_bound_names(var, &mut inner_locals);
            if let Some(f) = filter {
                check_names_in_expr(&f.node, f.span, globals, &inner_locals, diags);
            }
            check_names_in_expr(&elem.node, elem.span, globals, &inner_locals, diags);
        }
        Expr::Lambda { params, body } => {
            let mut inner_locals = locals.clone();
            for p in params {
                if let Some(def) = &p.default {
                    check_names_in_expr(&def.node, def.span, globals, &inner_locals, diags);
                }
                inner_locals.insert(p.name.clone());
            }
            match body {
                LambdaBody::Expr(e) => {
                    check_names_in_expr(&e.node, e.span, globals, &inner_locals, diags);
                }
                LambdaBody::Block(stmts) => {
                    check_names_in_stmts(stmts, globals, &mut inner_locals, diags);
                }
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            check_names_in_expr(&cond.node, cond.span, globals, locals, diags);
            check_names_in_expr(&then_expr.node, then_expr.span, globals, locals, diags);
            check_names_in_expr(&else_expr.node, else_expr.span, globals, locals, diags);
        }
        Expr::Realizes { proto, func } => {
            check_names_in_expr(&proto.node, proto.span, globals, locals, diags);
            check_names_in_expr(&func.node, func.span, globals, locals, diags);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            check_names_in_expr(&construction.node, construction.span, globals, locals, diags);
            check_names_in_expr(&ideal.node, ideal.span, globals, locals, diags);
            if let Some(sim) = simulator {
                check_names_in_expr(&sim.node, sim.span, globals, locals, diags);
            }
        }
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_) => {}
    }
}

fn is_dynamic_domain_ident(
    name: &str,
    globals: &BTreeSet<String>,
    locals: &BTreeSet<String>,
) -> bool {
    let rest = match name.strip_prefix("Z_").or_else(|| name.strip_prefix("F_")) {
        Some(r) if !r.is_empty() => r,
        _ => return false,
    };
    rest.bytes().all(|b| b.is_ascii_digit())
        || locals.contains(rest)
        || globals.contains(rest)
}

const FRONTIER_OPT_IN_NAMES: &[&str] = &[
    "TraitorTracing",
    "BroadcastEnc",
    "IPFE",
    "ABE",
    "PuncturedPRF",
    "iO",
    "VDF",
    "TLP",
    "LatticeTLP",
    "PQ_TLP",
    "FROST",
    "AdaptorSig",
    "PathORAM",
];

fn check_ident_in_scope(
    name: &str,
    span: Span,
    globals: &BTreeSet<String>,
    locals: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    if locals.contains(name)
        || globals.contains(name)
        || is_dynamic_domain_ident(name, globals, locals)
    {
        return;
    }

    if FRONTIER_OPT_IN_NAMES.contains(&name) {
        diags.push(
            DiagnosticEnvelope::error(
                "E_NAME_UNDEFINED",
                OvenVerdict::Raw,
                span,
                format!(
                    "frontier namespace `{name}` is opt-in and not in the default prelude; import it explicitly"
                ),
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair(format!("Add `import std.adv.{name}` at the top of the file.")),
        );
        return;
    }

    let sug = closest_match_in_sets(name, locals, globals);
    let msg = match &sug {
        Some(s) => format!("undefined identifier '{name}' (did you mean '{s}'?)"),
        None => format!("undefined identifier '{name}'"),
    };
    let mut d = DiagnosticEnvelope::error("E_NAME_UNDEFINED", OvenVerdict::Raw, span, msg)
        .with_cause(BurnCause::SyntaxOrTypeError);
    if let Some(s) = sug {
        d = d.with_repair(format!("Replace '{name}' with '{s}', or declare '{name}' in scope."));
    } else {
        d = d.with_repair(format!(
            "Declare '{name}' before use, fix the spelling, or import it from `std.*`."
        ));
    }
    diags.push(d);
}

fn levenshtein_dist(a: &str, b: &str) -> usize {
    let a_bytes = a.as_bytes();
    let b_bytes = b.as_bytes();
    let m = a_bytes.len();
    let n = b_bytes.len();
    if m == 0 {
        return n;
    }
    if n == 0 {
        return m;
    }
    let mut prev: Vec<usize> = (0..=n).collect();
    let mut curr = vec![0usize; n + 1];
    for i in 1..=m {
        curr[0] = i;
        for j in 1..=n {
            let cost = usize::from(a_bytes[i - 1] != b_bytes[j - 1]);
            curr[j] = (prev[j] + 1)
                .min(curr[j - 1] + 1)
                .min(prev[j - 1] + cost);
        }
        std::mem::swap(&mut prev, &mut curr);
    }
    prev[n]
}

fn closest_match_in_slice<'a>(needle: &str, candidates: &[&'a str]) -> Option<&'a str> {
    let needle_low = needle.to_ascii_lowercase();
    let max_dist = if needle.len() >= 6 { 3 } else { 2 };
    let mut best: Option<(usize, &'a str)> = None;
    for &cand in candidates {
        let dist = levenshtein_dist(&needle_low, &cand.to_ascii_lowercase());
        if dist > 0 && dist <= max_dist {
            if best.is_none_or(|(bd, _)| dist < bd) {
                best = Some((dist, cand));
            }
        }
    }
    best.map(|(_, c)| c)
}

fn closest_match_in_sets(
    needle: &str,
    locals: &BTreeSet<String>,
    globals: &BTreeSet<String>,
) -> Option<String> {
    let needle_low = needle.to_ascii_lowercase();
    let max_dist = if needle.len() >= 6 { 3 } else { 2 };
    let mut best: Option<(usize, &str)> = None;
    for cand in locals.iter().chain(globals.iter()) {
        if cand.starts_with("__l0_") || cand == "_" {
            continue;
        }
        let dist = levenshtein_dist(&needle_low, &cand.to_ascii_lowercase());
        if dist > 0 && dist <= max_dist {
            if best.is_none_or(|(bd, _)| dist < bd) {
                best = Some((dist, cand.as_str()));
            }
        }
    }
    best.map(|(_, c)| c.to_string())
}

// ---------------------------------------------------------------------------
// 19. Bidirectional Static Typechecking & Call Arity
//     (J.7-3, CHK-01, DCL-25, DCL-28, G12: E_TYPE_MISMATCH, E_TYPE_ARITY_MISMATCH)
// ---------------------------------------------------------------------------

fn check_static_types(
    ir: &TypedIr,
    all_decls: &[&Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let aliases = TypeAliasTable::from_decls(all_decls);
    let base_sigs = analyze_static_inverses(ir, &aliases, diags);
    let base_env: BTreeMap<String, CanonType> = BTreeMap::new();
    check_types_in_scope(&ir.ast.items, &aliases, &base_sigs, &base_env, diags);
}

fn inverse_sig_span_key(span: Span) -> String {
    format!("__invsig_span__{}:{}", span.start, span.end)
}

#[derive(Debug, Clone)]
struct StaticFnInfo {
    sig: FnSig,
    one_way: bool,
    inverse_attr: Option<(String, Span)>,
}

fn canon_type_is_finite_tab_domain(ty: &CanonType) -> bool {
    match ty {
        CanonType::Byte | CanonType::Bool => true,
        CanonType::Bits(Some(w)) => *w >= 1 && *w <= 16,
        CanonType::ZMod(ModSpec::Const(n)) | CanonType::Field(ModSpec::Const(n)) => {
            *n > 0 && *n <= 65_536
        }
        _ => false,
    }
}

fn derive_inverse_fn_sig(
    source: &FnSig,
    wrt_idx: usize,
    new_wrt_name: Option<String>,
) -> FnSig {
    let mut params = source.params.clone();
    if let Some((name, ty, _)) = params.get_mut(wrt_idx) {
        if let Some(new_name) = new_wrt_name {
            *name = new_name;
        }
        let old_ty = ty.clone();
        *ty = source.ret.clone();
        return FnSig {
            params,
            ret: old_ty,
        };
    }
    source.clone()
}

fn static_scheme_method_non_invertible_reason(
    info: &crate::schemes::SchemeInfo,
    kind: crate::schemes::SchemeKind,
    method: &crate::schemes::SchemeMethodInfo,
) -> Option<String> {
    use crate::schemes::SchemeKind;
    if info.one_way {
        return Some(format!(
            "scheme `{}` is marked @one_way and cannot be inverted",
            info.name
        ));
    }
    let role = method.role_key.as_deref();
    match kind {
        SchemeKind::PKE => {
            return Some(match role {
                Some("encrypt") => format!(
                    "public-key encryption: inverting `{}.encrypt` needs `sk`; call `{}.decrypt(sk, ct)`",
                    info.name, info.name
                ),
                Some("decrypt") => format!(
                    "public-key decryption: inverting `{}.decrypt` needs `sk`; use `{}.encrypt(pk, m)` with the public key",
                    info.name, info.name
                ),
                _ => format!(
                    "public-key scheme `{}` is not invertible without its secret key",
                    info.name
                ),
            });
        }
        SchemeKind::KEM => {
            return Some(format!(
                "key encapsulation: `{}.{}` is randomized / needs the decapsulation key; call `{}.decapsulate(sk, ct)`",
                info.name, method.name, info.name
            ));
        }
        SchemeKind::Sig => {
            return Some(format!(
                "signature scheme: `{}.{}` is one-way; verify with `{}.verify(pk, m, sig)`",
                info.name, method.name, info.name
            ));
        }
        SchemeKind::MAC => {
            return Some(format!(
                "message authentication code: `{}.{}` is one-way; verify with `{}.verify(k, m, tag)`",
                info.name, method.name, info.name
            ));
        }
        SchemeKind::Hash => {
            return Some(format!(
                "hash function: `{}.{}` is one-way and cannot be inverted",
                info.name, method.name
            ));
        }
        SchemeKind::SymEnc | SchemeKind::BlockCipher
            if info.probabilistic_encrypt
                && matches!(role, Some("encrypt") | Some("decrypt")) =>
        {
            return Some(format!(
                "probabilistic encryption: `{}.encrypt` is randomized and not a deterministic function; decrypt with `{}.decrypt(k, ct)`",
                info.name, info.name
            ));
        }
        _ => {}
    }
    match role {
        Some("encrypt") | Some("decrypt") | Some("encode") | Some("decode") => None,
        _ => Some(format!(
            "scheme `{}` method `{}` is not an invertible cipher/codec transformation",
            info.name, method.name
        )),
    }
}

fn static_scheme_method_inverse_sig(
    info: &crate::schemes::SchemeInfo,
    method: &crate::schemes::SchemeMethodInfo,
    wrt_override: Option<&str>,
) -> Result<FnSig, (&'static str, String)> {
    use crate::schemes::SchemeKind;
    let Some(kind) = info.effective_kind else {
        return Err((
            "E_INVERSE_NOT_FOUND",
            format!(
                "scheme `{}` has no known kind; cannot resolve inverse of `{}`",
                info.name, method.name
            ),
        ));
    };
    if let Some(reason) = static_scheme_method_non_invertible_reason(info, kind, method) {
        return Err(("E_NOT_INVERTIBLE", reason));
    }
    if !matches!(
        kind,
        SchemeKind::SymEnc | SchemeKind::BlockCipher | SchemeKind::Codec
    ) {
        return Err((
            "E_NOT_INVERTIBLE",
            format!("scheme `{}` ({}) is not invertible", info.name, kind),
        ));
    }
    let role = method.role_key.as_deref();
    let partner_role = match role {
        Some("encrypt") => Some("decrypt"),
        Some("decrypt") => Some("encrypt"),
        Some("encode") => Some("decode"),
        Some("decode") => Some("encode"),
        _ => None,
    };
    let partner = partner_role.and_then(|pr| {
        info.methods
            .iter()
            .find(|m| m.role_key.as_deref() == Some(pr))
    });
    let sig_from_method = |m: &crate::schemes::SchemeMethodInfo| FnSig {
        params: m
            .params
            .iter()
            .map(|p| (p.name.clone(), p.canon_ty.clone(), p.has_default))
            .collect(),
        ret: m.canon_ret.clone(),
    };
    if method.is_alias {
        if let Some(p) = partner.filter(|p| !p.is_alias) {
            return Ok(sig_from_method(p));
        }
        return Err((
            "E_NOT_INVERTIBLE",
            format!(
                "scheme `{}` alias `{}` has no concrete inverse method to resolve",
                info.name, method.name
            ),
        ));
    }
    let source = sig_from_method(method);
    let roles = info.roles.as_ref();
    let role_wrt_name: Option<String> = match role {
        Some("encrypt") | Some("encode") => roles.and_then(|r| r.msg.clone()),
        Some("decrypt") | Some("decode") => roles.and_then(|r| r.ct.first().cloned()),
        _ => None,
    };
    let wrt_idx = wrt_override
        .and_then(|n| source.params.iter().position(|(p, _, _)| p == n))
        .or_else(|| {
            role_wrt_name
                .as_deref()
                .and_then(|n| source.params.iter().position(|(p, _, _)| p == n))
        })
        .or_else(|| {
            if source.params.is_empty() {
                None
            } else {
                Some(source.params.len() - 1)
            }
        });
    let Some(wrt_idx) = wrt_idx else {
        return Err((
            "E_NOT_INVERTIBLE",
            format!(
                "scheme `{}` method `{}` has no parameter to invert",
                info.name, method.name
            ),
        ));
    };
    let wrt_name = source.params[wrt_idx].0.clone();
    let new_wrt_name = match role {
        Some("encrypt") | Some("encode") => roles.and_then(|r| r.ct.first().cloned()),
        Some("decrypt") | Some("decode") => roles.and_then(|r| r.msg.clone()),
        _ => None,
    };
    if partner.is_none() {
        let wrt_ty = &source.params[wrt_idx].1;
        if !canon_type_is_finite_tab_domain(wrt_ty) {
            return Err((
                "E_NOT_INVERTIBLE",
                format!(
                    "scheme `{}` has no inverse method for `{}`, and parameter `{}` has type `{}` which is not a small finite domain for tabulation",
                    info.name, method.name, wrt_name, wrt_ty
                ),
            ));
        }
    }
    Ok(derive_inverse_fn_sig(&source, wrt_idx, new_wrt_name))
}

struct StaticInverseAnalyzer<'a> {
    ir: &'a TypedIr,
    derive_ctx: crate::invert::DeriveContext,
    fn_infos: BTreeMap<String, StaticFnInfo>,
    sbox_sigs: BTreeMap<String, FnSig>,
    inverse_pairs: BTreeMap<String, String>,
    diags: &'a mut Vec<DiagnosticEnvelope>,
    span_sigs: BTreeMap<String, FnSig>,
    prefix: Vec<String>,
    current_scheme: Option<String>,
    locals: BTreeSet<String>,
    last_offending_span: Option<Span>,
}

impl<'a> StaticInverseAnalyzer<'a> {
    fn display_for(&self, name: &str) -> String {
        if self.prefix.is_empty() {
            name.to_string()
        } else {
            format!("{}.{name}", self.prefix.join("."))
        }
    }

    fn find_scheme(&self, path: &str) -> Option<&'a crate::schemes::SchemeInfo> {
        if let Some(s) = self
            .ir
            .schemes
            .iter()
            .find(|s| s.qualified_name == path)
        {
            return Some(s);
        }
        let suffix = format!(".{path}");
        let mut matches = self
            .ir
            .schemes
            .iter()
            .filter(|s| s.qualified_name.ends_with(&suffix));
        let first = matches.next()?;
        if matches.next().is_some() {
            return None;
        }
        Some(first)
    }

    fn resolve_free_fn(
        &mut self,
        display: &str,
        wrt_override: Option<&str>,
    ) -> Result<FnSig, (&'static str, String)> {
        let Some(info) = self.fn_infos.get(display) else {
            return Err((
                "E_INVERSE_NOT_FOUND",
                format!("unknown inverse target `{display}`"),
            ));
        };
        if let Some(partner) = self.inverse_pairs.get(display) {
            if let Some(pi) = self.fn_infos.get(partner) {
                return Ok(pi.sig.clone());
            }
            return Err((
                "E_INVERSE_NOT_FOUND",
                format!("registered inverse `{partner}` for `{display}` was not found"),
            ));
        }
        if info.one_way {
            return Err((
                "E_NOT_INVERTIBLE",
                format!("function `{display}` is marked @one_way and cannot be inverted"),
            ));
        }
        if info.sig.params.is_empty() {
            return Err((
                "E_NOT_INVERTIBLE",
                format!("zero-argument function `{display}` has no wrt parameter to invert"),
            ));
        }
        let wrt_idx = match wrt_override {
            Some(name) => match info.sig.params.iter().position(|(p, _, _)| p == name) {
                Some(i) => i,
                None => {
                    return Err((
                        "E_NOT_INVERTIBLE",
                        format!("function `{display}` has no parameter named `{name}`"),
                    ))
                }
            },
            None => 0,
        };
        // For a known free function, resolve the inverse signature statically
        // (swap the wrt parameter type with the return type). Tier B tables are
        // checked lazily at runtime; for non-finite domains validate Tier C
        // derivation eagerly so unsupported statements report E_NOT_INVERTIBLE
        // with the offending statement span.
        let (wrt_name, wrt_ty, _) = &info.sig.params[wrt_idx];
        if !canon_type_is_finite_tab_domain(wrt_ty) {
            if let Some(decl) = self.derive_ctx.functions.get(display).cloned() {
                if let Err(err) = crate::invert::derive_inverse(&decl, wrt_name, &self.derive_ctx) {
                    if err.span.line > 0 {
                        self.last_offending_span = Some(err.span);
                    }
                    let loc = if err.span.line > 0 {
                        format!(" (offending statement at line {}, col {})", err.span.line, err.span.col)
                    } else {
                        String::new()
                    };
                    let hint = err
                        .hint
                        .as_ref()
                        .map(|h| format!(" Hint: {h}"))
                        .unwrap_or_default();
                    return Err((
                        "E_NOT_INVERTIBLE",
                        format!("function `{display}` cannot be inverted by Tier C derivation: {}{hint}{loc}", err.reason),
                    ));
                }
            }
        }
        Ok(derive_inverse_fn_sig(&info.sig, wrt_idx, None))
    }

    fn resolve_target(
        &mut self,
        target: &Expr,
        wrt_override: Option<&str>,
    ) -> Option<Result<FnSig, (&'static str, String)>> {
        match target {
            Expr::Ident(name) => {
                if let Some(sname) = &self.current_scheme {
                    if let Some(info) = self.find_scheme(sname) {
                        if let Some(m) = info.methods.iter().find(|m| &m.name == name) {
                            return Some(static_scheme_method_inverse_sig(
                                info,
                                m,
                                wrt_override,
                            ));
                        }
                    }
                }
                let candidate = self.display_for(name);
                if self.sbox_sigs.contains_key(&candidate) {
                    return Some(static_resolve_sbox_sig(&self.sbox_sigs, &candidate));
                }
                if self.sbox_sigs.contains_key(name) {
                    return Some(static_resolve_sbox_sig(&self.sbox_sigs, name));
                }
                if self.fn_infos.contains_key(&candidate) {
                    return Some(self.resolve_free_fn(&candidate, wrt_override));
                }
                if self.fn_infos.contains_key(name) {
                    return Some(self.resolve_free_fn(name, wrt_override));
                }
                if self.locals.contains(name) {
                    return None;
                }
                // Not a statically known function: defer to runtime unless it
                // looks like a direct unbound identifier target.
                Some(Err((
                    "E_INVERSE_NOT_FOUND",
                    format!("unknown function `{name}` in inverse expression `{name}^-1`"),
                )))
            }
            Expr::Field { base, field } => {
                let base_path = static_field_base_path(&base.node)?;
                if let Some(info) = self.find_scheme(&base_path) {
                    let Some(m) = info.methods.iter().find(|m| &m.name == field) else {
                        return Some(Err((
                            "E_INVERSE_NOT_FOUND",
                            format!(
                                "scheme `{}` has no method `{field}` to invert",
                                info.qualified_name
                            ),
                        )));
                    };
                    return Some(static_scheme_method_inverse_sig(info, m, wrt_override));
                }
                let sbox_path = format!("{base_path}.{field}");
                if self.sbox_sigs.contains_key(&sbox_path) {
                    return Some(static_resolve_sbox_sig(&self.sbox_sigs, &sbox_path));
                }
                // Imported/module-valued bases are resolved dynamically at runtime.
                None
            }
            _ => None,
        }
    }

    fn check_inverse_at(
        &mut self,
        report_span: Span,
        target: &Expr,
        wrt_override: Option<&str>,
    ) {
        self.last_offending_span = None;
        match self.resolve_target(target, wrt_override) {
            Some(Ok(sig)) => {
                self.span_sigs
                    .insert(inverse_sig_span_key(report_span), sig);
            }
            Some(Err((code, msg))) => {
                let span = self.last_offending_span.take().unwrap_or(report_span);
                self.diags.push(
                    DiagnosticEnvelope::error(code, OvenVerdict::Raw, span, msg)
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(
                            "Use an invertible scheme/codec method, register `@inverse(f)`, tabulate over a small finite parameter domain, or call the explicit inverse directly.",
                        ),
                );
            }
            None => {}
        }
    }

    fn maybe_check_inv_call(
        &mut self,
        call_span: Span,
        callee: &Expr,
        args: &[CallArg],
    ) {
        if callee_base_name(callee) != Some("inv") {
            return;
        }
        let Some(first) = args.first() else {
            return;
        };
        let target_expr = &first.value.node;
        let is_known_target = match target_expr {
            Expr::Ident(name) => {
                self.fn_infos.contains_key(name)
                    || self.fn_infos.contains_key(&self.display_for(name))
                    || self.sbox_sigs.contains_key(name)
                    || self.sbox_sigs.contains_key(&self.display_for(name))
                    || self.current_scheme.as_ref().is_some_and(|s| {
                        self.find_scheme(s)
                            .is_some_and(|info| info.methods.iter().any(|m| &m.name == name))
                    })
            }
            Expr::Field { base, field } => static_field_base_path(&base.node)
                .and_then(|p| self.find_scheme(&p).map(|info| (info, field)))
                .is_some(),
            _ => false,
        };
        if !is_known_target {
            return;
        }
        let wrt_override = args
            .iter()
            .find(|a| a.name.as_deref() == Some("wrt"))
            .and_then(|a| match &a.value.node {
                Expr::Str(s) => Some(s.as_str()),
                _ => None,
            })
            .or_else(|| {
                args.get(1).and_then(|a| {
                    if a.name.is_none() {
                        match &a.value.node {
                            Expr::Str(s) => Some(s.as_str()),
                            _ => None,
                        }
                    } else {
                        None
                    }
                })
            });
        self.check_inverse_at(call_span, target_expr, wrt_override);
    }

    fn walk_expr(&mut self, expr: &Spanned<Expr>) {
        match &expr.node {
            Expr::Unary {
                op: UnaryOp::Inv,
                expr: inner,
            } => {
                self.check_inverse_at(expr.span, &inner.node, None);
                self.walk_expr(inner);
            }
            Expr::Call {
                callee,
                using,
                args,
            } => {
                self.maybe_check_inv_call(expr.span, &callee.node, args);
                self.walk_expr(callee);
                for (_, e) in using {
                    self.walk_expr(e);
                }
                for a in args {
                    self.walk_expr(&a.value);
                }
            }
            Expr::Unary { expr: inner, .. }
            | Expr::Card(inner)
            | Expr::Prob(inner)
            | Expr::InlineSample(inner) => self.walk_expr(inner),
            Expr::Binary { lhs, rhs, .. } => {
                self.walk_expr(lhs);
                self.walk_expr(rhs);
            }
            Expr::Field { base, .. } => self.walk_expr(base),
            Expr::Index { base, index } => {
                self.walk_expr(base);
                self.walk_expr(index);
            }
            Expr::Slice { base, start, end } => {
                self.walk_expr(base);
                if let Some(s) = start {
                    self.walk_expr(s);
                }
                if let Some(e) = end {
                    self.walk_expr(e);
                }
            }
            Expr::Range { start, end, .. } => {
                self.walk_expr(start);
                self.walk_expr(end);
            }
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
                for x in xs {
                    self.walk_expr(x);
                }
            }
            Expr::Map(xs) => {
                for (k, v) in xs {
                    self.walk_expr(k);
                    self.walk_expr(v);
                }
            }
            Expr::ListComp {
                elem,
                var,
                iter,
                filter,
            }
            | Expr::SetComp {
                elem,
                var,
                iter,
                filter,
            } => {
                self.walk_expr(iter);
                let mut names = Vec::new();
                collect_pattern_idents(var, &mut names);
                let saved: Vec<String> = names
                    .into_iter()
                    .filter(|n| self.locals.insert(n.clone()))
                    .collect();
                self.walk_expr(elem);
                if let Some(f) = filter {
                    self.walk_expr(f);
                }
                for n in saved {
                    self.locals.remove(&n);
                }
            }
            Expr::Lambda { params, body } => {
                let mut saved = Vec::new();
                for p in params {
                    if let Some(d) = &p.default {
                        self.walk_expr(d);
                    }
                    if self.locals.insert(p.name.clone()) {
                        saved.push(p.name.clone());
                    }
                }
                match body {
                    LambdaBody::Expr(e) => self.walk_expr(e),
                    LambdaBody::Block(stmts) => self.walk_stmts(stmts),
                }
                for n in saved {
                    self.locals.remove(&n);
                }
            }
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                self.walk_expr(cond);
                self.walk_expr(then_expr);
                self.walk_expr(else_expr);
            }
            Expr::Realizes { proto, func } => {
                self.walk_expr(proto);
                self.walk_expr(func);
            }
            Expr::Indiff {
                construction,
                ideal,
                simulator,
            } => {
                self.walk_expr(construction);
                self.walk_expr(ideal);
                if let Some(s) = simulator {
                    self.walk_expr(s);
                }
            }
            _ => {}
        }
    }

    fn walk_stmts(&mut self, stmts: &[Spanned<Stmt>]) {
        for s in stmts {
            self.walk_stmt(&s.node);
        }
    }

    fn walk_stmt(&mut self, stmt: &Stmt) {
        match stmt {
                Stmt::Assign { pattern, value, .. } => {
                    self.walk_expr(value);
                    let mut names = Vec::new();
                    collect_pattern_idents(pattern, &mut names);
                    for n in names {
                        self.locals.insert(n);
                    }
                }
                Stmt::Sample { pattern, dist } => {
                    self.walk_expr(dist);
                    let mut names = Vec::new();
                    collect_pattern_idents(pattern, &mut names);
                    for n in names {
                        self.locals.insert(n);
                    }
                }
                Stmt::Recv { pattern, source, .. } => {
                    self.walk_expr(source);
                    let mut names = Vec::new();
                    collect_pattern_idents(pattern, &mut names);
                    for n in names {
                        self.locals.insert(n);
                    }
                }
                Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => self.walk_expr(cond),
                Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => self.walk_expr(e),
                Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => self.walk_expr(e),
                Stmt::For { var, iter, body } => {
                    self.walk_expr(iter);
                    let mut names = Vec::new();
                    collect_pattern_idents(var, &mut names);
                    let mut saved = Vec::new();
                    for n in names {
                        if self.locals.insert(n.clone()) {
                            saved.push(n);
                        }
                    }
                    self.walk_stmts(body);
                    for n in saved {
                        self.locals.remove(&n);
                    }
                }
                Stmt::While { cond, body, .. } => {
                    self.walk_expr(cond);
                    self.walk_stmts(body);
                }
                Stmt::Loop { body } => self.walk_stmts(body),
                Stmt::If {
                    cond,
                    then_branch,
                    else_branch,
                } => {
                    self.walk_expr(cond);
                    let base = self.locals.clone();
                    self.walk_stmts(then_branch);
                    self.locals = base.clone();
                    if let Some(eb) = else_branch {
                        self.walk_stmts(eb);
                        self.locals = base;
                    }
                }
                Stmt::Match { scrutinee, arms } => {
                    self.walk_expr(scrutinee);
                    let base = self.locals.clone();
                    for (pat, body) in arms {
                        self.locals = base.clone();
                        let mut names = Vec::new();
                        collect_pattern_idents(pat, &mut names);
                        for n in names {
                            self.locals.insert(n);
                        }
                        self.walk_stmts(body);
                    }
                    self.locals = base;
                }
                _ => {}
        }
    }

    fn walk_proto_stmts(&mut self, stmts: &[Spanned<ProtoStmt>]) {
        for ps in stmts {
            match &ps.node {
                ProtoStmt::State(entries) => {
                    for (name, e) in entries {
                        self.walk_expr(e);
                        self.locals.insert(name.clone());
                    }
                }
                ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                    self.walk_proto_stmts(body)
                }
                ProtoStmt::LoopRound { var, range, body } => {
                    self.walk_expr(range);
                    let saved = self.locals.insert(var.clone());
                    self.walk_proto_stmts(body);
                    if saved {
                        self.locals.remove(var);
                    }
                }
                ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                    self.walk_stmts(body)
                }
                ProtoStmt::SendArrow { msg, .. } => self.walk_expr(msg),
                ProtoStmt::Stmt(s) => self.walk_stmt(s),
            }
        }
    }

    fn walk_top_decls(&mut self, items: &[Spanned<TopDecl>]) {
        for item in items {
            // Pre-bind value-like names declared in this scope so algebraic
            // inverses like `M^-1` on a const matrix are not mistaken for
            // unknown function targets.
            match &item.node {
                TopDecl::Const { name, .. }
                | TopDecl::SecParam { name, .. }
                | TopDecl::SchemeAlias { name, .. } => {
                    self.locals.insert(name.clone());
                }
                TopDecl::Algebra { name, .. } => {
                    self.locals.insert(name.clone());
                }
                TopDecl::Import(imports) => {
                    for imp in imports {
                        if let Some(alias) = &imp.alias {
                            self.locals.insert(alias.clone());
                        }
                        if !imp.group.is_empty() {
                            for member in &imp.group {
                                self.locals.insert(member.clone());
                            }
                        } else if let Some(last) = imp.path.last() {
                            self.locals.insert(last.clone());
                        }
                    }
                }
                _ => {}
            }
        }
        for item in items {
            match &item.node {
                TopDecl::Module { name, params, body, .. } => {
                    let saved_locals = self.locals.clone();
                    for p in params {
                        if let Some(d) = &p.default {
                            self.walk_expr(d);
                        }
                        self.locals.insert(p.name.clone());
                    }
                    self.prefix.push(name.clone());
                    self.walk_top_decls(body);
                    self.prefix.pop();
                    self.locals = saved_locals;
                }
                TopDecl::Scheme { name, params, body, .. } => {
                    let saved_locals = self.locals.clone();
                    let saved_scheme = self.current_scheme.clone();
                    for p in params {
                        if let Some(d) = &p.default {
                            self.walk_expr(d);
                        }
                        self.locals.insert(p.name.clone());
                    }
                    self.prefix.push(name.clone());
                    self.current_scheme = Some(self.prefix.join("."));
                    self.walk_top_decls(body);
                    self.current_scheme = saved_scheme;
                    self.prefix.pop();
                    self.locals = saved_locals;
                }
                TopDecl::Fn {
                    name,
                    params,
                    body,
                    ..
                } => {
                    let saved_locals = self.locals.clone();
                    for p in params {
                        if let Some(d) = &p.default {
                            self.walk_expr(d);
                        }
                        self.locals.insert(p.name.clone());
                    }
                    self.prefix.push(name.clone());
                    self.walk_stmts(body);
                    self.prefix.pop();
                    self.locals = saved_locals;
                }
                TopDecl::Const { value, .. } => self.walk_expr(value),
                TopDecl::SchemeAlias { value, .. } => self.walk_expr(value),
                TopDecl::Test { body, .. } | TopDecl::Property { body, .. } => {
                    let saved = self.locals.clone();
                    self.walk_stmts(body);
                    self.locals = saved;
                }
                TopDecl::Stmt(s) => {
                    let saved = self.locals.clone();
                    self.walk_stmt(s);
                    self.locals = saved;
                }
                TopDecl::SBox {
                    param,
                    table,
                    body,
                    ..
                } => {
                    let saved = self.locals.clone();
                    self.locals.insert(param.name.clone());
                    if let Some(tbl) = table {
                        for e in tbl {
                            self.walk_expr(e);
                        }
                    }
                    self.walk_stmts(body);
                    self.locals = saved;
                }
                TopDecl::Protocol { params, body, .. } => {
                    let saved = self.locals.clone();
                    for p in params {
                        self.locals.insert(p.name.clone());
                    }
                    self.walk_proto_stmts(body);
                    self.locals = saved;
                }
                TopDecl::Functionality { params, body, .. } => {
                    let saved = self.locals.clone();
                    for p in params {
                        self.locals.insert(p.name.clone());
                    }
                    self.walk_proto_stmts(body);
                    self.locals = saved;
                }
                _ => {}
            }
        }
    }
}

fn static_field_base_path(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(name) => Some(name.clone()),
        Expr::Field { base, field } => {
            let prefix = static_field_base_path(&base.node)?;
            Some(format!("{prefix}.{field}"))
        }
        _ => None,
    }
}

fn collect_static_fn_infos(
    items: &[Spanned<TopDecl>],
    prefix: &mut Vec<String>,
    aliases: &TypeAliasTable,
    out: &mut BTreeMap<String, StaticFnInfo>,
) {
    for item in items {
        match &item.node {
            TopDecl::Module { name, body, .. } | TopDecl::Scheme { name, body, .. } => {
                prefix.push(name.clone());
                collect_static_fn_infos(body, prefix, aliases, out);
                prefix.pop();
            }
            TopDecl::Fn {
                attrs,
                name,
                params,
                ret,
                ..
            } => {
                let display = if prefix.is_empty() {
                    name.clone()
                } else {
                    format!("{}.{name}", prefix.join("."))
                };
                let sig = FnSig::from_ast(params, ret.as_ref(), aliases);
                let one_way = attrs.iter().any(|a| a.name == "one_way");
                let inverse_attr = attrs.iter().find(|a| a.name == "inverse").and_then(|a| {
                    a.args.first().and_then(|arg| match &arg.value.node {
                        Expr::Ident(t) => Some((t.clone(), a.span)),
                        _ => None,
                    })
                });
                out.insert(
                    display,
                    StaticFnInfo {
                        sig,
                        one_way,
                        inverse_attr,
                    },
                );
            }
            _ => {}
        }
    }
}

fn collect_static_sbox_sigs(
    items: &[Spanned<TopDecl>],
    prefix: &mut Vec<String>,
    aliases: &TypeAliasTable,
    out: &mut BTreeMap<String, FnSig>,
) {
    for item in items {
        match &item.node {
            TopDecl::Module { name, body, .. } | TopDecl::Scheme { name, body, .. } => {
                prefix.push(name.clone());
                collect_static_sbox_sigs(body, prefix, aliases, out);
                prefix.pop();
            }
            TopDecl::SBox { name, param, ret, .. } => {
                let display = if prefix.is_empty() {
                    name.clone()
                } else {
                    format!("{}.{name}", prefix.join("."))
                };
                let sig = FnSig::from_ast(
                    std::slice::from_ref(param),
                    ret.as_ref(),
                    aliases,
                );
                out.insert(display, sig);
            }
            _ => {}
        }
    }
}

fn static_resolve_sbox_sig(
    sbox_sigs: &BTreeMap<String, FnSig>,
    display: &str,
) -> Result<FnSig, (&'static str, String)> {
    let Some(sig) = sbox_sigs.get(display) else {
        return Err((
            "E_INVERSE_NOT_FOUND",
            format!("unknown inverse target `{display}`"),
        ));
    };
    if sig.params.is_empty() {
        return Err((
            "E_NOT_INVERTIBLE",
            format!("sbox `{display}` has no parameter to invert"),
        ));
    }
    let (wrt_name, wrt_ty, _) = &sig.params[0];
    if !canon_type_is_finite_tab_domain(wrt_ty) {
        return Err((
            "E_NOT_INVERTIBLE",
            format!(
                "cannot invert sbox `{display}` by tabulation: parameter `{wrt_name}` has type `{wrt_ty}` which is not a small finite domain"
            ),
        ));
    }
    Ok(derive_inverse_fn_sig(sig, 0, None))
}

fn analyze_static_inverses(
    ir: &TypedIr,
    aliases: &TypeAliasTable,
    diags: &mut Vec<DiagnosticEnvelope>,
) -> BTreeMap<String, FnSig> {
    let mut fn_infos = BTreeMap::new();
    let mut prefix = Vec::new();
    collect_static_fn_infos(&ir.ast.items, &mut prefix, aliases, &mut fn_infos);
    let mut inverse_pairs = BTreeMap::new();
    for (display, info) in &fn_infos {
        if let Some((target, attr_span)) = &info.inverse_attr {
            let parent = display.rsplit_once('.').map(|(p, _)| p);
            let candidate = parent
                .map(|p| format!("{p}.{target}"))
                .filter(|c| fn_infos.contains_key(c));
            let resolved = candidate
                .or_else(|| fn_infos.contains_key(target).then(|| target.clone()));
            match resolved {
                Some(partner) => {
                    inverse_pairs.insert(display.clone(), partner.clone());
                    inverse_pairs.insert(partner, display.clone());
                }
                None => {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_INVERSE_NOT_FOUND",
                            OvenVerdict::Raw,
                            *attr_span,
                            format!(
                                "@inverse({target}) on `{display}` references an unknown function `{target}`"
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(
                            "Ensure the `@inverse(...)` argument names a function declared in scope.",
                        ),
                    );
                }
            }
        }
    }
    let mut sbox_sigs = BTreeMap::new();
    collect_static_sbox_sigs(&ir.ast.items, &mut prefix, aliases, &mut sbox_sigs);
    let derive_ctx = crate::invert::context_from_source_file(&ir.ast);
    let mut analyzer = StaticInverseAnalyzer {
        ir,
        derive_ctx,
        fn_infos,
        sbox_sigs,
        inverse_pairs,
        diags,
        span_sigs: BTreeMap::new(),
        prefix: Vec::new(),
        current_scheme: None,
        locals: BTreeSet::new(),
        last_offending_span: None,
    };
    analyzer.walk_top_decls(&ir.ast.items);
    analyzer.span_sigs
}

fn check_types_in_scope(
    items: &[Spanned<TopDecl>],
    aliases: &TypeAliasTable,
    outer_sigs: &BTreeMap<String, FnSig>,
    outer_env: &BTreeMap<String, CanonType>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    // Merge local `TopDecl::Fn` signatures into scope.
    let mut sigs = outer_sigs.clone();
    for item in items {
        if let TopDecl::Fn {
            name, params, ret, ..
        } = &item.node
        {
            sigs.insert(
                name.clone(),
                FnSig::from_ast(params, ret.as_ref(), aliases),
            );
        }
    }

    // Seed scope value environment with `SecParam` and `Const` declarations.
    let mut scope_env = outer_env.clone();
    for item in items {
        match &item.node {
            TopDecl::SecParam { name, .. } => {
                scope_env.insert(name.clone(), CanonType::Nat);
            }
            TopDecl::Const { name, ty, .. } => {
                if let Some(ty_expr) = ty {
                    scope_env.insert(name.clone(), canonicalize_type(ty_expr, aliases));
                }
            }
            _ => {}
        }
    }

    // Check declarations in this scope.
    for item in items {
        match &item.node {
            TopDecl::Const { name, ty, value } => {
                let actual =
                    check_and_infer_expr(&value.node, value.span, &scope_env, aliases, &sigs, diags);
                if let Some(ty_expr) = ty {
                    let expected = canonicalize_type(ty_expr, aliases);
                    check_value_against_expected(
                        &value.node,
                        value.span,
                        &actual,
                        &expected,
                        &format!("const '{name}'"),
                        diags,
                    );
                    scope_env.insert(name.clone(), expected);
                } else {
                    scope_env.insert(name.clone(), actual);
                }
            }
            TopDecl::Fn {
                name,
                params,
                ret,
                body,
                ..
            } => {
                let mut fn_env = scope_env.clone();
                for p in params {
                    let p_ty = p
                        .ty
                        .as_ref()
                        .map(|t| canonicalize_type(t, aliases))
                        .unwrap_or(CanonType::Any);
                    if let Some(def) = &p.default {
                        let def_ty = check_and_infer_expr(
                            &def.node, def.span, &fn_env, aliases, &sigs, diags,
                        );
                        if p.ty.is_some() {
                            check_value_against_expected(
                                &def.node,
                                def.span,
                                &def_ty,
                                &p_ty,
                                &format!("default value for parameter '{}' of fn '{name}'", p.name),
                                diags,
                            );
                        }
                    }
                    fn_env.insert(p.name.clone(), p_ty);
                }
                let ret_canon = ret.as_ref().map(|r| canonicalize_type(r, aliases));
                check_stmts_types(
                    body,
                    &mut fn_env,
                    aliases,
                    &sigs,
                    ret_canon.as_ref(),
                    Some(name.as_str()),
                    diags,
                );
            }
            TopDecl::ZkTx {
                name,
                public_params,
                private_params,
                state,
                requires,
                ..
            } => {
                let mut zk_env = scope_env.clone();
                for p in public_params.iter().chain(private_params.iter()) {
                    let p_ty = p
                        .ty
                        .as_ref()
                        .map(|t| canonicalize_type(t, aliases))
                        .unwrap_or(CanonType::Any);
                    if let Some(def) = &p.default {
                        let def_ty = check_and_infer_expr(
                            &def.node, def.span, &zk_env, aliases, &sigs, diags,
                        );
                        if p.ty.is_some() {
                            check_value_against_expected(
                                &def.node,
                                def.span,
                                &def_ty,
                                &p_ty,
                                &format!("default value for parameter '{}' of zk_tx '{name}'", p.name),
                                diags,
                            );
                        }
                    }
                    zk_env.insert(p.name.clone(), p_ty);
                }
                for (sname, e) in state {
                    let ty = check_and_infer_expr(&e.node, e.span, &zk_env, aliases, &sigs, diags);
                    zk_env.insert(sname.clone(), ty);
                }
                for req in requires {
                    if let Stmt::Expr(expr) = &req.node {
                        let actual = check_and_infer_expr(
                            &expr.node, expr.span, &zk_env, aliases, &sigs, diags,
                        );
                        check_value_against_expected(
                            &expr.node,
                            expr.span,
                            &actual,
                            &CanonType::Bool,
                            &format!("zk_tx '{name}' require predicate"),
                            diags,
                        );
                    }
                }
            }
            TopDecl::Test { body, .. }
            | TopDecl::Property { body, .. }
            | TopDecl::Bench { body, .. } => {
                let mut test_env = scope_env.clone();
                check_stmts_types(body, &mut test_env, aliases, &sigs, None, None, diags);
            }
            TopDecl::SchemeAlias { name, value, .. } => {
                let ty = check_and_infer_expr(&value.node, value.span, &scope_env, aliases, &sigs, diags);
                scope_env.insert(name.clone(), ty);
            }
            TopDecl::Stmt(stmt) => {
                check_stmt_types(stmt, item.span, &mut scope_env, aliases, &sigs, None, None, diags);
            }
            TopDecl::Module { params, body, .. }
            | TopDecl::Scheme { params, body, .. }
            | TopDecl::Algebra { params, body, .. } => {
                let mut child_env = scope_env.clone();
                for p in params {
                    let p_ty = p
                        .ty
                        .as_ref()
                        .map(|t| canonicalize_type(t, aliases))
                        .unwrap_or_else(|| {
                            if p.is_secparam {
                                CanonType::Nat
                            } else {
                                CanonType::Any
                            }
                        });
                    if let Some(def) = &p.default {
                        let def_ty = check_and_infer_expr(
                            &def.node, def.span, &child_env, aliases, &sigs, diags,
                        );
                        if p.ty.is_some() {
                            check_value_against_expected(
                                &def.node,
                                def.span,
                                &def_ty,
                                &p_ty,
                                &format!("default value for parameter '{}'", p.name),
                                diags,
                            );
                        }
                    }
                    child_env.insert(p.name.clone(), p_ty);
                }
                check_types_in_scope(body, aliases, &sigs, &child_env, diags);
            }
            TopDecl::Reduction {
                params,
                body,
                methods,
                ..
            } => {
                let mut red_env = scope_env.clone();
                for p in params {
                    let p_ty = p
                        .ty
                        .as_ref()
                        .map(|t| canonicalize_type(t, aliases))
                        .unwrap_or(CanonType::Any);
                    if let Some(def) = &p.default {
                        let def_ty = check_and_infer_expr(
                            &def.node, def.span, &red_env, aliases, &sigs, diags,
                        );
                        if p.ty.is_some() {
                            check_value_against_expected(
                                &def.node,
                                def.span,
                                &def_ty,
                                &p_ty,
                                &format!("default value for parameter '{}'", p.name),
                                diags,
                            );
                        }
                    }
                    red_env.insert(p.name.clone(), p_ty);
                }
                if !body.is_empty() {
                    check_stmts_types(body, &mut red_env, aliases, &sigs, None, None, diags);
                }
                if !methods.is_empty() {
                    check_types_in_scope(methods, aliases, &sigs, &red_env, diags);
                }
            }
            TopDecl::Protocol {
                params,
                parties,
                oracles,
                cohorts,
                body,
                ..
            } => {
                // DS:EXT-GW5-151: statically typecheck protocol bodies (rounds, party blocks,
                // handlers, samples, and binary operators like `na xor "a"`).
                let mut proto_env = scope_env.clone();
                for p in params {
                    let p_ty = p
                        .ty
                        .as_ref()
                        .map(|t| canonicalize_type(t, aliases))
                        .unwrap_or(CanonType::Any);
                    if let Some(def) = &p.default {
                        let def_ty = check_and_infer_expr(
                            &def.node, def.span, &proto_env, aliases, &sigs, diags,
                        );
                        if p.ty.is_some() {
                            check_value_against_expected(
                                &def.node,
                                def.span,
                                &def_ty,
                                &p_ty,
                                &format!("default value for parameter '{}'", p.name),
                                diags,
                            );
                        }
                    }
                    proto_env.insert(p.name.clone(), p_ty);
                }
                for p in parties {
                    proto_env.entry(p.clone()).or_insert(CanonType::Any);
                }
                for (oname, _) in oracles {
                    proto_env.entry(oname.clone()).or_insert(CanonType::Any);
                }
                for c in cohorts {
                    proto_env.entry(c.node.name.clone()).or_insert(CanonType::Any);
                }
                let mut party_envs: BTreeMap<String, BTreeMap<String, CanonType>> = BTreeMap::new();
                check_proto_types(
                    body,
                    &mut proto_env,
                    &mut party_envs,
                    aliases,
                    &sigs,
                    diags,
                );
            }
            TopDecl::Functionality {
                params,
                parties,
                state,
                cohorts,
                body,
                ..
            } => {
                let mut func_env = scope_env.clone();
                for p in params {
                    let p_ty = p
                        .ty
                        .as_ref()
                        .map(|t| canonicalize_type(t, aliases))
                        .unwrap_or(CanonType::Any);
                    if let Some(def) = &p.default {
                        let def_ty = check_and_infer_expr(
                            &def.node, def.span, &func_env, aliases, &sigs, diags,
                        );
                        if p.ty.is_some() {
                            check_value_against_expected(
                                &def.node,
                                def.span,
                                &def_ty,
                                &p_ty,
                                &format!("default value for parameter '{}'", p.name),
                                diags,
                            );
                        }
                    }
                    func_env.insert(p.name.clone(), p_ty);
                }
                for p in parties {
                    func_env.entry(p.clone()).or_insert(CanonType::Any);
                }
                for c in cohorts {
                    func_env.entry(c.node.name.clone()).or_insert(CanonType::Any);
                }
                for (sname, expr) in state {
                    let ty = check_and_infer_expr(
                        &expr.node, expr.span, &func_env, aliases, &sigs, diags,
                    );
                    func_env.insert(sname.clone(), ty);
                }
                let mut party_envs: BTreeMap<String, BTreeMap<String, CanonType>> = BTreeMap::new();
                check_proto_types(
                    body,
                    &mut func_env,
                    &mut party_envs,
                    aliases,
                    &sigs,
                    diags,
                );
            }
            TopDecl::Game {
                params,
                patches,
                body,
                ..
            } => {
                let mut game_env = scope_env.clone();
                for p in params {
                    let p_ty = p
                        .ty
                        .as_ref()
                        .map(|t| canonicalize_type(t, aliases))
                        .unwrap_or(CanonType::Any);
                    if let Some(def) = &p.default {
                        let def_ty = check_and_infer_expr(
                            &def.node, def.span, &game_env, aliases, &sigs, diags,
                        );
                        if p.ty.is_some() {
                            check_value_against_expected(
                                &def.node,
                                def.span,
                                &def_ty,
                                &p_ty,
                                &format!("default value for parameter '{}'", p.name),
                                diags,
                            );
                        }
                    }
                    game_env.insert(p.name.clone(), p_ty);
                }
                for p in patches {
                    match &p.node {
                        GamePatch::Replace {
                            target,
                            replacement,
                        } => {
                            let _ = check_and_infer_expr(
                                &target.node,
                                target.span,
                                &game_env,
                                aliases,
                                &sigs,
                                diags,
                            );
                            let _ = check_and_infer_expr(
                                &replacement.node,
                                replacement.span,
                                &game_env,
                                aliases,
                                &sigs,
                                diags,
                            );
                        }
                        GamePatch::OnHandler {
                            args, guard, body, ..
                        } => {
                            let mut h_env = game_env.clone();
                            let mut h_names = BTreeSet::new();
                            for a in args {
                                collect_handler_arg_bindings(&a.node, &mut h_names);
                            }
                            for name in h_names {
                                h_env.insert(name, CanonType::Any);
                            }
                            if let Some(g) = guard {
                                let g_ty = check_and_infer_expr(
                                    &g.node, g.span, &h_env, aliases, &sigs, diags,
                                );
                                if g_ty.is_concrete_non_bool() {
                                    diags.push(
                                        DiagnosticEnvelope::error(
                                            "E_TYPE_MISMATCH",
                                            OvenVerdict::Raw,
                                            g.span,
                                            format!("handler guard must be `Bool`, got `{g_ty}`"),
                                        )
                                        .with_cause(BurnCause::SyntaxOrTypeError),
                                    );
                                }
                            }
                            check_stmts_types(body, &mut h_env, aliases, &sigs, None, None, diags);
                        }
                        GamePatch::Stmt(s) => {
                            check_stmt_types(
                                s,
                                p.span,
                                &mut game_env,
                                aliases,
                                &sigs,
                                None,
                                None,
                                diags,
                            );
                        }
                    }
                }
                check_stmts_types(body, &mut game_env, aliases, &sigs, None, None, diags);
            }
            TopDecl::Simulator { body, .. } => {
                let mut sim_env = scope_env.clone();
                check_stmts_types(body, &mut sim_env, aliases, &sigs, None, None, diags);
            }
            TopDecl::Impl { .. } => {
                // D1: do not typecheck `impl` bodies.
            }
            _ => {}
        }
    }
}

fn check_proto_types(
    body: &[Spanned<ProtoStmt>],
    proto_env: &mut BTreeMap<String, CanonType>,
    party_envs: &mut BTreeMap<String, BTreeMap<String, CanonType>>,
    aliases: &TypeAliasTable,
    sigs: &BTreeMap<String, FnSig>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for ps in body {
        match &ps.node {
            ProtoStmt::State(fields) => {
                for (sname, expr) in fields {
                    let ty = check_and_infer_expr(
                        &expr.node, expr.span, proto_env, aliases, sigs, diags,
                    );
                    proto_env.insert(sname.clone(), ty);
                }
            }
            ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                check_proto_types(body, proto_env, party_envs, aliases, sigs, diags);
            }
            ProtoStmt::LoopRound { var, range, body } => {
                let _ = check_and_infer_expr(
                    &range.node,
                    range.span,
                    proto_env,
                    aliases,
                    sigs,
                    diags,
                );
                let prev = proto_env.insert(var.clone(), CanonType::Int);
                check_proto_types(body, proto_env, party_envs, aliases, sigs, diags);
                match prev {
                    Some(t) => {
                        proto_env.insert(var.clone(), t);
                    }
                    None => {
                        proto_env.remove(var);
                    }
                }
            }
            ProtoStmt::PartyBlock { party, body } => {
                let mut penv = proto_env.clone();
                if let Some(existing) = party_envs.get(party) {
                    for (k, v) in existing {
                        penv.insert(k.clone(), v.clone());
                    }
                }
                check_stmts_types(body, &mut penv, aliases, sigs, None, None, diags);
                let entry = party_envs.entry(party.clone()).or_default();
                for (k, v) in penv {
                    if proto_env.get(&k) != Some(&v) {
                        entry.insert(k, v);
                    }
                }
            }
            ProtoStmt::OnHandler {
                args, guard, body, ..
            } => {
                let mut h_env = proto_env.clone();
                let mut h_names = BTreeSet::new();
                for a in args {
                    collect_handler_arg_bindings(&a.node, &mut h_names);
                }
                for name in h_names {
                    h_env.insert(name, CanonType::Any);
                }
                if let Some(g) = guard {
                    let g_ty =
                        check_and_infer_expr(&g.node, g.span, &h_env, aliases, sigs, diags);
                    if g_ty.is_concrete_non_bool() {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_TYPE_MISMATCH",
                                OvenVerdict::Raw,
                                g.span,
                                format!("handler guard must be `Bool`, got `{g_ty}`"),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError),
                        );
                    }
                }
                check_stmts_types(body, &mut h_env, aliases, sigs, None, None, diags);
            }
            ProtoStmt::SendArrow { from, to, msg } => {
                let mut s_env = proto_env.clone();
                if let Some(existing) = party_envs.get(from) {
                    for (k, v) in existing {
                        s_env.insert(k.clone(), v.clone());
                    }
                }
                let msg_ty =
                    check_and_infer_expr(&msg.node, msg.span, &s_env, aliases, sigs, diags);
                if let Expr::Ident(v) = &msg.node {
                    if !proto_env.contains_key(v) {
                        party_envs
                            .entry(to.clone())
                            .or_default()
                            .entry(v.clone())
                            .or_insert(msg_ty);
                    }
                }
            }
            ProtoStmt::Stmt(st) => {
                check_stmt_types(st, ps.span, proto_env, aliases, sigs, None, None, diags);
            }
        }
    }
}


fn check_value_against_expected(
    expr: &Expr,
    span: Span,
    actual: &CanonType,
    expected: &CanonType,
    context: &str,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    // Fixed-width bitvector / Byte range check for integer literals (e.g. `const K: Bits(8) = 0x1FF`).
    match expected {
        CanonType::Bits(Some(w)) => {
            if let Expr::Int(n) = expr {
                let overflow = *n < 0 || (*w < 128 && (*n as u128) >= (1u128 << *w));
                if overflow {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_MISMATCH",
                            OvenVerdict::Raw,
                            span,
                            format!(
                                "{context} expects `Bits({w})`, but integer literal `{n}` does not fit in {w} bits (valid range 0..2^{w})"
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(format!(
                            "Use a value within 0..2^{w} or widen the declared type from `Bits({w})`."
                        )),
                    );
                    return;
                }
            } else if let Expr::BigInt(_) = expr {
                if let Some(val) = eval_const_u128(expr) {
                    if *w < 128 && val >= (1u128 << *w) {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_TYPE_MISMATCH",
                                OvenVerdict::Raw,
                                span,
                                format!(
                                    "{context} expects `Bits({w})`, but literal exceeds {w} bits"
                                ),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError)
                            .with_repair(format!(
                                "Use a value within 0..2^{w} or widen `Bits({w})`."
                            )),
                        );
                        return;
                    }
                }
            } else if let Expr::Bits { width: Some(bw), .. } = expr {
                if (*bw as u64) != *w {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_MISMATCH",
                            OvenVerdict::Raw,
                            span,
                            format!(
                                "{context} expects `Bits({w})`, got fixed-width bit literal of width {bw}"
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(format!("Match the literal width suffix to `:{w}`.")),
                    );
                    return;
                }
            }
        }
        CanonType::Byte => {
            if let Expr::Int(n) = expr {
                if *n < 0 || *n > 255 {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_MISMATCH",
                            OvenVerdict::Raw,
                            span,
                            format!(
                                "{context} expects `Byte`, but integer literal `{n}` is outside 0..=255"
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair("Use a byte value in 0..=255 or change the type to `Int`."),
                    );
                    return;
                }
            }
        }
        _ => {}
    }

    if !types_compatible(actual, expected) {
        let mixes_bits_int = matches!(actual, CanonType::Bits(_))
            && matches!(
                expected,
                CanonType::Int | CanonType::Nat | CanonType::ZMod(_) | CanonType::Field(_)
            )
            || matches!(expected, CanonType::Bits(_))
                && matches!(
                    actual,
                    CanonType::Int | CanonType::Nat | CanonType::ZMod(_) | CanonType::Field(_)
                );
        let repair = if mixes_bits_int {
            "`Bits(n)` and `Int` are distinct types; convert explicitly with `int(x)` or `bits(x, n)` (or use a width-suffixed bitvector literal such as `0x1b:8`).".to_string()
        } else {
            format!(
                "Ensure the expression evaluates to `{expected}` or update the type annotation."
            )
        };
        diags.push(
            DiagnosticEnvelope::error(
                "E_TYPE_MISMATCH",
                OvenVerdict::Raw,
                span,
                format!("{context} expects `{expected}`, got `{actual}`"),
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair(repair),
        );
    }
}

fn check_stmts_types(
    stmts: &[Spanned<Stmt>],
    env: &mut BTreeMap<String, CanonType>,
    aliases: &TypeAliasTable,
    sigs: &BTreeMap<String, FnSig>,
    expected_ret: Option<&CanonType>,
    fn_name: Option<&str>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for s in stmts {
        check_stmt_types(
            &s.node,
            s.span,
            env,
            aliases,
            sigs,
            expected_ret,
            fn_name,
            diags,
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn check_stmt_types(
    stmt: &Stmt,
    span: Span,
    env: &mut BTreeMap<String, CanonType>,
    aliases: &TypeAliasTable,
    sigs: &BTreeMap<String, FnSig>,
    expected_ret: Option<&CanonType>,
    fn_name: Option<&str>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let _ = span;
    match stmt {
        Stmt::Assign { pattern, ty, value } => {
            let val_ty = check_and_infer_expr(&value.node, value.span, env, aliases, sigs, diags);
            if let Some(ty_expr) = ty {
                let ann_ty = canonicalize_type(ty_expr, aliases);
                let target_desc = match pattern {
                    Pattern::Ident(n) => format!("assignment to '{n}'"),
                    _ => "typed assignment".to_string(),
                };
                check_value_against_expected(
                    &value.node,
                    value.span,
                    &val_ty,
                    &ann_ty,
                    &target_desc,
                    diags,
                );
                bind_pattern_type(pattern, ann_ty, env);
            } else {
                bind_pattern_type(pattern, val_ty, env);
            }
        }
        Stmt::Sample { pattern, dist } => {
            let _ = check_and_infer_expr(&dist.node, dist.span, env, aliases, sigs, diags);
            let sampled_ty = infer_sampled_domain_type(&dist.node, aliases);
            bind_pattern_type(pattern, sampled_ty, env);
        }
        Stmt::Recv {
            pattern, source, ..
        } => {
            let _ = check_and_infer_expr(&source.node, source.span, env, aliases, sigs, diags);
            bind_pattern_type(pattern, CanonType::Any, env);
        }
        Stmt::Return(Some(expr)) => {
            let expr_ty = check_and_infer_expr(&expr.node, expr.span, env, aliases, sigs, diags);
            if let Some(ret_ty) = expected_ret {
                let ctx = match fn_name {
                    Some(n) => format!("return statement in fn '{n}'"),
                    None => "return statement".to_string(),
                };
                check_value_against_expected(&expr.node, expr.span, &expr_ty, ret_ty, &ctx, diags);
            }
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let cond_ty = check_and_infer_expr(&cond.node, cond.span, env, aliases, sigs, diags);
            if cond_ty.is_concrete_non_bool() {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        cond.span,
                        format!("`if` condition must be `Bool`, got `{cond_ty}`"),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair("Use a boolean comparison (e.g. `x != 0`, `len(s) > 0`) as the `if` condition."),
                );
            }
            let mut then_env = env.clone();
            check_stmts_types(
                then_branch,
                &mut then_env,
                aliases,
                sigs,
                expected_ret,
                fn_name,
                diags,
            );
            let mut else_env = env.clone();
            if let Some(eb) = else_branch {
                check_stmts_types(
                    eb,
                    &mut else_env,
                    aliases,
                    sigs,
                    expected_ret,
                    fn_name,
                    diags,
                );
            }
            merge_branch_envs(env, &then_env, &else_env);
        }
        Stmt::While {
            cond,
            expected_iters,
            body,
        } => {
            let cond_ty = check_and_infer_expr(&cond.node, cond.span, env, aliases, sigs, diags);
            if cond_ty.is_concrete_non_bool() {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        cond.span,
                        format!("`while` condition must be `Bool`, got `{cond_ty}`"),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair("Use a boolean expression as the `while` loop condition."),
                );
            }
            if let Some(ei) = expected_iters {
                let _ = check_and_infer_expr(&ei.node, ei.span, env, aliases, sigs, diags);
            }
            let mut loop_env = env.clone();
            check_stmts_types(
                body,
                &mut loop_env,
                aliases,
                sigs,
                expected_ret,
                fn_name,
                diags,
            );
            merge_single_branch_env(env, &loop_env);
        }
        Stmt::Loop { body } => {
            let mut loop_env = env.clone();
            check_stmts_types(
                body,
                &mut loop_env,
                aliases,
                sigs,
                expected_ret,
                fn_name,
                diags,
            );
            merge_single_branch_env(env, &loop_env);
        }
        Stmt::For { var, iter, body } => {
            let iter_ty = check_and_infer_expr(&iter.node, iter.span, env, aliases, sigs, diags);
            let elem_ty = match iter_ty {
                CanonType::Array(e, _) | CanonType::Set(e) => *e,
                CanonType::Bytes => CanonType::Byte,
                CanonType::Str => CanonType::Str,
                _ => CanonType::Any,
            };
            let mut loop_env = env.clone();
            bind_pattern_type(var, elem_ty, &mut loop_env);
            check_stmts_types(
                body,
                &mut loop_env,
                aliases,
                sigs,
                expected_ret,
                fn_name,
                diags,
            );
            merge_single_branch_env(env, &loop_env);
        }
        Stmt::Match { scrutinee, arms } => {
            let _ = check_and_infer_expr(&scrutinee.node, scrutinee.span, env, aliases, sigs, diags);
            for (pat, body) in arms {
                let mut arm_env = env.clone();
                bind_pattern_type(pat, CanonType::Any, &mut arm_env);
                check_stmts_types(
                    body,
                    &mut arm_env,
                    aliases,
                    sigs,
                    expected_ret,
                    fn_name,
                    diags,
                );
            }
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            let _ = check_and_infer_expr(&cond.node, cond.span, env, aliases, sigs, diags);
        }
        Stmt::Expr(e) | Stmt::Output(e) | Stmt::Yield(e) => {
            let _ = check_and_infer_expr(&e.node, e.span, env, aliases, sigs, diags);
        }
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            let _ = check_and_infer_expr(&msg.node, msg.span, env, aliases, sigs, diags);
        }
        Stmt::Print(xs) | Stmt::Log(xs) => {
            for x in xs {
                let _ = check_and_infer_expr(&x.node, x.span, env, aliases, sigs, diags);
            }
        }
        Stmt::Break(Some(e)) => {
            let _ = check_and_infer_expr(&e.node, e.span, env, aliases, sigs, diags);
        }
        Stmt::BigO { target, vary } => {
            let _ = check_and_infer_expr(&target.node, target.span, env, aliases, sigs, diags);
            for (vname, vexpr) in vary {
                let vty =
                    check_and_infer_expr(&vexpr.node, vexpr.span, env, aliases, sigs, diags);
                match &vexpr.node {
                    Expr::Range {
                        start,
                        end,
                        inclusive,
                    } => {
                        let st =
                            check_and_infer_expr(&start.node, start.span, env, aliases, sigs, diags);
                        let et =
                            check_and_infer_expr(&end.node, end.span, env, aliases, sigs, diags);
                        if !matches!(st, CanonType::Int | CanonType::Nat | CanonType::Any)
                            || !matches!(et, CanonType::Int | CanonType::Nat | CanonType::Any)
                        {
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_TYPE_MISMATCH",
                                    OvenVerdict::Raw,
                                    vexpr.span,
                                    format!(
                                        "big_o `vary` entry `{vname}` range bounds must be `Int`, got `{st}..{et}`"
                                    ),
                                )
                                .with_cause(BurnCause::SyntaxOrTypeError)
                                .with_repair("Write an integer range such as `vary = (n: 1..16)`."),
                            );
                        } else if let Some(msg) = crate::bigo::validate_bigo_vary_range(
                            vname,
                            &start.node,
                            &end.node,
                            *inclusive,
                        ) {
                            // Kimi:RT-4-17 & Q3.8:EXT-GW5-18/19: reject reversed or huge ranges.
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_TYPE_MISMATCH",
                                    OvenVerdict::Raw,
                                    vexpr.span,
                                    msg,
                                )
                                .with_cause(BurnCause::SyntaxOrTypeError)
                                .with_repair(format!(
                                    "Use a non-reversed integer range with span <= {}, e.g. `vary = ({vname}: 1..16)`.",
                                    crate::bigo::MAX_VARY_SPAN
                                )),
                            );
                        }
                    }
                    _ if !matches!(vty, CanonType::Array(_, _) | CanonType::Any) => {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_TYPE_MISMATCH",
                                OvenVerdict::Raw,
                                vexpr.span,
                                format!(
                                    "big_o `vary` entry `{vname}` must be an integer range or list, got `{vty}`"
                                ),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError)
                            .with_repair("Write an integer range such as `vary = (n: 1..16)`."),
                        );
                    }
                    _ => {
                        if let CanonType::Array(elem, _) = &vty {
                            if !matches!(
                                elem.as_ref(),
                                CanonType::Int | CanonType::Nat | CanonType::Any
                            ) {
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_TYPE_MISMATCH",
                                        OvenVerdict::Raw,
                                        vexpr.span,
                                        format!(
                                            "big_o `vary` entry `{vname}` list elements must be `Int`, got `{elem}`"
                                        ),
                                    )
                                    .with_cause(BurnCause::SyntaxOrTypeError)
                                    .with_repair(
                                        "Use an integer list such as `vary = (n: [1, 4, 16])` or range `1..16`.",
                                    ),
                                );
                            }
                        }
                    }
                }
            }
        }
        _ => {}
    }
}

fn bind_pattern_type(pat: &Pattern, ty: CanonType, env: &mut BTreeMap<String, CanonType>) {
    match pat {
        Pattern::Ident(name) if name != "_" => {
            env.insert(name.clone(), ty);
        }
        Pattern::Tuple(ps) => {
            if let CanonType::Tuple(ts) = ty {
                for (i, p) in ps.iter().enumerate() {
                    let elem_ty = ts.get(i).cloned().unwrap_or(CanonType::Any);
                    bind_pattern_type(p, elem_ty, env);
                }
            } else {
                for p in ps {
                    bind_pattern_type(p, CanonType::Any, env);
                }
            }
        }
        Pattern::Constructor { args, .. } => {
            for p in args {
                bind_pattern_type(p, CanonType::Any, env);
            }
        }
        _ => {}
    }
}

fn merge_branch_envs(
    base: &mut BTreeMap<String, CanonType>,
    a: &BTreeMap<String, CanonType>,
    b: &BTreeMap<String, CanonType>,
) {
    let mut keys: BTreeSet<&String> = BTreeSet::new();
    keys.extend(a.keys());
    keys.extend(b.keys());
    for k in keys {
        match (a.get(k), b.get(k)) {
            (Some(ta), Some(tb)) if ta == tb => {
                base.insert(k.clone(), ta.clone());
            }
            (Some(_), Some(_)) => {
                base.insert(k.clone(), CanonType::Any);
            }
            (Some(t), None) | (None, Some(t)) => {
                if !base.contains_key(k) {
                    base.insert(k.clone(), t.clone());
                } else {
                    base.insert(k.clone(), CanonType::Any);
                }
            }
            (None, None) => {}
        }
    }
}

fn merge_single_branch_env(
    base: &mut BTreeMap<String, CanonType>,
    branch: &BTreeMap<String, CanonType>,
) {
    for (k, v) in branch {
        match base.get(k) {
            Some(prev) if prev == v => {}
            Some(_) => {
                base.insert(k.clone(), CanonType::Any);
            }
            None => {
                base.insert(k.clone(), v.clone());
            }
        }
    }
}

fn infer_sampled_domain_type(dist: &Expr, aliases: &TypeAliasTable) -> CanonType {
    match dist {
        Expr::Ident(name) => {
            let te = TypeExpr::Named {
                path: vec![name.clone()],
                args: Vec::new(),
            };
            let c = canonicalize_type(&te, aliases);
            if matches!(c, CanonType::Named(_)) {
                CanonType::Any
            } else {
                c
            }
        }
        Expr::Call { callee, args, .. } => match callee_base_name(&callee.node) {
            Some("Bits") => {
                let w = args
                    .first()
                    .and_then(|a| eval_const_u128(&a.value.node))
                    .and_then(|v| u64::try_from(v).ok());
                CanonType::Bits(w)
            }
            Some("uniform") => args
                .first()
                .map(|a| infer_sampled_domain_type(&a.value.node, aliases))
                .unwrap_or(CanonType::Any),
            Some("bernoulli") => CanonType::Bool,
            Some("cbd" | "discrete_gauss") => CanonType::Int,
            Some("laplace") => CanonType::Float,
            _ => CanonType::Any,
        },
        _ => CanonType::Any,
    }
}

fn check_and_infer_expr(
    expr: &Expr,
    span: Span,
    env: &BTreeMap<String, CanonType>,
    aliases: &TypeAliasTable,
    sigs: &BTreeMap<String, FnSig>,
    diags: &mut Vec<DiagnosticEnvelope>,
) -> CanonType {
    match expr {
        Expr::Int(_) | Expr::BigInt(_) => CanonType::Int,
        Expr::Float(_) => CanonType::Float,
        Expr::Bool(_) => CanonType::Bool,
        Expr::Str(_) => CanonType::Str,
        Expr::Bits { width, .. } => CanonType::Bits(width.map(|w| w as u64)),
        Expr::HexBytes(_) => CanonType::Bytes,
        Expr::Ident(name) => env.get(name).cloned().unwrap_or(CanonType::Any),
        Expr::Unary { op, expr: inner } => {
            let inner_ty =
                check_and_infer_expr(&inner.node, inner.span, env, aliases, sigs, diags);
            match op {
                UnaryOp::Not => {
                    if inner_ty.is_concrete_non_bool() {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_TYPE_MISMATCH",
                                OvenVerdict::Raw,
                                span,
                                format!("logical `not` requires `Bool`, got `{inner_ty}`"),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError)
                            .with_repair("Apply `not` only to boolean expressions."),
                        );
                    }
                    CanonType::Bool
                }
                UnaryOp::Neg => {
                    if matches!(inner_ty, CanonType::Bool | CanonType::Str) {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_TYPE_MISMATCH",
                                OvenVerdict::Raw,
                                span,
                                format!("unary `-` cannot be applied to `{inner_ty}`"),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError)
                            .with_repair("Apply unary `-` only to numeric operands."),
                        );
                    }
                    inner_ty
                }
                UnaryOp::BitNot => {
                    if matches!(inner_ty, CanonType::Str) {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_TYPE_MISMATCH",
                                OvenVerdict::Raw,
                                span,
                                format!("bitwise `~` cannot be applied to `{inner_ty}`"),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError),
                        );
                    }
                    inner_ty
                }
                UnaryOp::Inv => {
                    if let Some(sig) = sigs.get(&inverse_sig_span_key(span)) {
                        return CanonType::Fn(
                            sig.params.iter().map(|(_, t, _)| t.clone()).collect(),
                            Box::new(sig.ret.clone()),
                        );
                    }
                    if matches!(inner_ty, CanonType::Bool | CanonType::Str) {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_TYPE_MISMATCH",
                                OvenVerdict::Raw,
                                span,
                                format!("postfix `^-1` cannot be applied to `{inner_ty}`"),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError)
                            .with_repair("Apply `^-1` only to invertible algebraic values or functions."),
                        );
                    }
                    inner_ty
                }
            }
        }
        Expr::Binary { op, lhs, rhs } => {
            let l_ty = check_and_infer_expr(&lhs.node, lhs.span, env, aliases, sigs, diags);
            let r_ty = check_and_infer_expr(&rhs.node, rhs.span, env, aliases, sigs, diags);
            if let Some((message, repair)) =
                comparison_rule(*op, &l_ty, &r_ty, &lhs.node, &rhs.node)
            {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        message,
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(repair),
                );
            }
            check_binary_op(*op, span, &l_ty, &r_ty, diags)
        }
        Expr::Call {
            callee,
            using,
            args,
        } => {
            let _ = check_and_infer_expr(&callee.node, callee.span, env, aliases, sigs, diags);
            for (_, v) in using {
                let _ = check_and_infer_expr(&v.node, v.span, env, aliases, sigs, diags);
            }
            for a in args {
                let _ = check_and_infer_expr(&a.value.node, a.value.span, env, aliases, sigs, diags);
            }

            // Static arity/return check for statically resolved inverse callees.
            if let Some(sig) = sigs.get(&inverse_sig_span_key(callee.span)) {
                check_call_arity("inverse function", sig, args, span, diags);
                return sig.ret.clone();
            }

            // Static arity check for calls to locally declared `TopDecl::Fn` not shadowed by a local var.
            if let Expr::Ident(fname) = &callee.node {
                if !env.contains_key(fname) {
                    if let Some(sig) = sigs.get(fname) {
                        check_call_arity(fname, sig, args, span, diags);
                        return sig.ret.clone();
                    }
                } else if let Some(CanonType::Fn(_, ret)) = env.get(fname) {
                    return (**ret).clone();
                }
            }

            if callee_base_name(&callee.node) == Some("bits") {
                let w = args
                    .get(1)
                    .and_then(|a| eval_const_u128(&a.value.node))
                    .and_then(|v| u64::try_from(v).ok());
                return CanonType::Bits(w);
            }
            infer_builtin_call_ret(&callee.node)
        }
        Expr::Field { base, .. } => {
            let _ = check_and_infer_expr(&base.node, base.span, env, aliases, sigs, diags);
            CanonType::Any
        }
        Expr::Index { base, index } => {
            let b_ty = check_and_infer_expr(&base.node, base.span, env, aliases, sigs, diags);
            let _ = check_and_infer_expr(&index.node, index.span, env, aliases, sigs, diags);
            match b_ty {
                CanonType::Array(elem, _) => *elem,
                CanonType::Bytes => CanonType::Byte,
                CanonType::Map(_, v) => *v,
                _ => CanonType::Any,
            }
        }
        Expr::Slice { base, start, end } => {
            let b_ty = check_and_infer_expr(&base.node, base.span, env, aliases, sigs, diags);
            if let Some(s) = start {
                let _ = check_and_infer_expr(&s.node, s.span, env, aliases, sigs, diags);
            }
            if let Some(e) = end {
                let _ = check_and_infer_expr(&e.node, e.span, env, aliases, sigs, diags);
            }
            match b_ty {
                CanonType::Array(elem, _) => CanonType::Array(elem, None),
                CanonType::Bytes => CanonType::Bytes,
                CanonType::Str => CanonType::Str,
                _ => CanonType::Any,
            }
        }
        Expr::Range { start, end, .. } => {
            let _ = check_and_infer_expr(&start.node, start.span, env, aliases, sigs, diags);
            let _ = check_and_infer_expr(&end.node, end.span, env, aliases, sigs, diags);
            CanonType::Array(Box::new(CanonType::Int), None)
        }
        Expr::Tuple(xs) => {
            if xs.is_empty() {
                CanonType::Unit
            } else {
                let elem_tys = xs
                    .iter()
                    .map(|x| check_and_infer_expr(&x.node, x.span, env, aliases, sigs, diags))
                    .collect();
                CanonType::Tuple(elem_tys)
            }
        }
        Expr::List(xs) => {
            if xs.is_empty() {
                CanonType::Array(Box::new(CanonType::Any), None)
            } else {
                let mut elem_ty: Option<CanonType> = None;
                for x in xs {
                    let t = check_and_infer_expr(&x.node, x.span, env, aliases, sigs, diags);
                    elem_ty = match elem_ty {
                        None => Some(t),
                        Some(prev) if prev == t => Some(prev),
                        Some(prev) if types_compatible(&prev, &t) => Some(prev),
                        Some(_) => Some(CanonType::Any),
                    };
                }
                CanonType::Array(
                    Box::new(elem_ty.unwrap_or(CanonType::Any)),
                    Some(xs.len() as u64),
                )
            }
        }
        Expr::Set(xs) => {
            let mut elem_ty = CanonType::Any;
            for (i, x) in xs.iter().enumerate() {
                let t = check_and_infer_expr(&x.node, x.span, env, aliases, sigs, diags);
                if i == 0 {
                    elem_ty = t;
                } else if elem_ty != t {
                    elem_ty = CanonType::Any;
                }
            }
            CanonType::Set(Box::new(elem_ty))
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                if !matches!(k.node, Expr::Ident(_)) {
                    let _ = check_and_infer_expr(&k.node, k.span, env, aliases, sigs, diags);
                }
                let _ = check_and_infer_expr(&v.node, v.span, env, aliases, sigs, diags);
            }
            CanonType::Map(Box::new(CanonType::Any), Box::new(CanonType::Any))
        }
        Expr::ListComp {
            elem,
            var,
            iter,
            filter,
        } => {
            let iter_ty = check_and_infer_expr(&iter.node, iter.span, env, aliases, sigs, diags);
            let mut inner = env.clone();
            let item_ty = match iter_ty {
                CanonType::Array(e, _) | CanonType::Set(e) => *e,
                CanonType::Bytes => CanonType::Byte,
                _ => CanonType::Any,
            };
            bind_pattern_type(var, item_ty, &mut inner);
            if let Some(f) = filter {
                let f_ty = check_and_infer_expr(&f.node, f.span, &inner, aliases, sigs, diags);
                if f_ty.is_concrete_non_bool() {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_MISMATCH",
                            OvenVerdict::Raw,
                            f.span,
                            format!("comprehension filter must be `Bool`, got `{f_ty}`"),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError),
                    );
                }
            }
            let e_ty = check_and_infer_expr(&elem.node, elem.span, &inner, aliases, sigs, diags);
            CanonType::Array(Box::new(e_ty), None)
        }
        Expr::SetComp {
            elem,
            var,
            iter,
            filter,
        } => {
            let iter_ty = check_and_infer_expr(&iter.node, iter.span, env, aliases, sigs, diags);
            let mut inner = env.clone();
            let item_ty = match iter_ty {
                CanonType::Array(e, _) | CanonType::Set(e) => *e,
                CanonType::Bytes => CanonType::Byte,
                _ => CanonType::Any,
            };
            bind_pattern_type(var, item_ty, &mut inner);
            if let Some(f) = filter {
                let f_ty = check_and_infer_expr(&f.node, f.span, &inner, aliases, sigs, diags);
                if f_ty.is_concrete_non_bool() {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_MISMATCH",
                            OvenVerdict::Raw,
                            f.span,
                            format!("set comprehension filter must be `Bool`, got `{f_ty}`"),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError),
                    );
                }
            }
            let e_ty = check_and_infer_expr(&elem.node, elem.span, &inner, aliases, sigs, diags);
            CanonType::Set(Box::new(e_ty))
        }
        Expr::Lambda { params, body } => {
            let mut inner = env.clone();
            let mut p_tys = Vec::with_capacity(params.len());
            for p in params {
                let t = p
                    .ty
                    .as_ref()
                    .map(|te| canonicalize_type(te, aliases))
                    .unwrap_or(CanonType::Any);
                inner.insert(p.name.clone(), t.clone());
                p_tys.push(t);
            }
            let ret_ty = match body {
                LambdaBody::Expr(e) => {
                    check_and_infer_expr(&e.node, e.span, &inner, aliases, sigs, diags)
                }
                LambdaBody::Block(stmts) => {
                    check_stmts_types(stmts, &mut inner, aliases, sigs, None, None, diags);
                    CanonType::Any
                }
            };
            CanonType::Fn(p_tys, Box::new(ret_ty))
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            let cond_ty = check_and_infer_expr(&cond.node, cond.span, env, aliases, sigs, diags);
            if cond_ty.is_concrete_non_bool() {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        cond.span,
                        format!("`if` expression condition must be `Bool`, got `{cond_ty}`"),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError),
                );
            }
            let t_ty =
                check_and_infer_expr(&then_expr.node, then_expr.span, env, aliases, sigs, diags);
            let e_ty =
                check_and_infer_expr(&else_expr.node, else_expr.span, env, aliases, sigs, diags);
            if t_ty == e_ty {
                t_ty
            } else if matches!(t_ty, CanonType::Any) {
                e_ty
            } else if matches!(e_ty, CanonType::Any) {
                t_ty
            } else {
                CanonType::Any
            }
        }
        Expr::InlineSample(inner) => {
            let _ = check_and_infer_expr(&inner.node, inner.span, env, aliases, sigs, diags);
            infer_sampled_domain_type(&inner.node, aliases)
        }
        Expr::Card(inner) => {
            let _ = check_and_infer_expr(&inner.node, inner.span, env, aliases, sigs, diags);
            CanonType::Nat
        }
        Expr::Prob(inner) => {
            let _ = check_and_infer_expr(&inner.node, inner.span, env, aliases, sigs, diags);
            CanonType::Float
        }
        Expr::Realizes { .. } | Expr::Indiff { .. } => CanonType::Bool,
    }
}

fn check_binary_op(
    op: BinOp,
    span: Span,
    lhs: &CanonType,
    rhs: &CanonType,
    diags: &mut Vec<DiagnosticEnvelope>,
) -> CanonType {
    match op {
        BinOp::Add => {
            if matches!(lhs, CanonType::Bool) || matches!(rhs, CanonType::Bool) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        format!("operator `+` cannot be applied to `{lhs}` and `{rhs}`"),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair("Convert boolean values explicitly or use logical operators (`and`, `or`)."),
                );
                return CanonType::Any;
            }
            if (matches!(lhs, CanonType::Str) && !matches!(rhs, CanonType::Str | CanonType::Any))
                || (matches!(rhs, CanonType::Str)
                    && !matches!(lhs, CanonType::Str | CanonType::Any))
            {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        format!("cannot add `{lhs}` and `{rhs}` (convert non-string with `str(...)`)"),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair("Wrap non-string operands in `str(...)` for string concatenation."),
                );
                return CanonType::Any;
            }
            if matches!(lhs, CanonType::Str) || matches!(rhs, CanonType::Str) {
                CanonType::Str
            } else if let CanonType::Array(e, _) = lhs {
                CanonType::Array(e.clone(), None)
            } else if let CanonType::Array(e, _) = rhs {
                CanonType::Array(e.clone(), None)
            } else if matches!(lhs, CanonType::Bytes) && matches!(rhs, CanonType::Bytes) {
                CanonType::Bytes
            } else if lhs.is_numeric() && rhs.is_numeric() {
                combine_numeric_types(lhs, rhs)
            } else {
                CanonType::Any
            }
        }
        BinOp::Sub | BinOp::Div | BinOp::Mod => {
            let sym = match op {
                BinOp::Sub => "-",
                BinOp::Div => "/",
                BinOp::Mod => "%",
                _ => unreachable!(),
            };
            if matches!(lhs, CanonType::Bool | CanonType::Str)
                || matches!(rhs, CanonType::Bool | CanonType::Str)
            {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        format!("operator `{sym}` cannot be applied to `{lhs}` and `{rhs}`"),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!("Use numeric operands with `{sym}`.")),
                );
                return CanonType::Any;
            }
            if op == BinOp::Sub && (matches!(lhs, CanonType::Set(_)) || matches!(rhs, CanonType::Set(_))) {
                return if matches!(lhs, CanonType::Set(_)) {
                    lhs.clone()
                } else {
                    rhs.clone()
                };
            }
            if lhs.is_numeric() && rhs.is_numeric() {
                combine_numeric_types(lhs, rhs)
            } else {
                CanonType::Any
            }
        }
        BinOp::Mul => {
            if matches!(lhs, CanonType::Bool) || matches!(rhs, CanonType::Bool) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        format!("operator `*` cannot be applied to `{lhs}` and `{rhs}`"),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair("Use numeric operands with `*`."),
                );
                return CanonType::Any;
            }
            if matches!(lhs, CanonType::Str) && matches!(rhs, CanonType::Str) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        "operator `*` cannot multiply two `Str` values".to_string(),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError),
                );
                return CanonType::Any;
            }
            match (lhs, rhs) {
                (CanonType::Array(e, _), r) if r.is_numeric() => CanonType::Array(e.clone(), None),
                (l, CanonType::Array(e, _)) if l.is_numeric() => CanonType::Array(e.clone(), None),
                (CanonType::Bytes, r) if r.is_numeric() => CanonType::Bytes,
                (l, CanonType::Bytes) if l.is_numeric() => CanonType::Bytes,
                (CanonType::Str, r) if r.is_numeric() => CanonType::Str,
                (l, CanonType::Str) if l.is_numeric() => CanonType::Str,
                (l, r) if l.is_concrete_numeric() && r.is_concrete_numeric() => {
                    combine_numeric_types(l, r)
                }
                _ => CanonType::Any,
            }
        }
        BinOp::Pow => {
            if matches!(lhs, CanonType::Bool | CanonType::Str)
                || matches!(rhs, CanonType::Bool | CanonType::Str)
            {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        format!("operator `^` cannot be applied to `{lhs}` and `{rhs}`"),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError),
                );
                return CanonType::Any;
            }
            if lhs.is_concrete_numeric() && rhs.is_concrete_numeric() {
                combine_numeric_types(lhs, rhs)
            } else {
                CanonType::Any
            }
        }
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => CanonType::Bool,
        BinOp::And | BinOp::Or | BinOp::Implies | BinOp::Iff => {
            let sym = match op {
                BinOp::And => "and",
                BinOp::Or => "or",
                BinOp::Implies => "implies",
                BinOp::Iff => "iff",
                _ => unreachable!(),
            };
            if lhs.is_concrete_non_bool() || rhs.is_concrete_non_bool() {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        format!(
                            "logical operator `{sym}` requires `Bool` operands, got `{lhs}` and `{rhs}`"
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!("Use boolean expressions with `{sym}`.")),
                );
            }
            CanonType::Bool
        }
        BinOp::Eq | BinOp::Ne | BinOp::In => CanonType::Bool,
        BinOp::Concat => {
            if lhs.is_bytes_like() || rhs.is_bytes_like() {
                CanonType::Bytes
            } else if matches!(lhs, CanonType::Str) && matches!(rhs, CanonType::Str) {
                CanonType::Str
            } else {
                CanonType::Any
            }
        }
        BinOp::Xor
        | BinOp::BitAnd
        | BinOp::BitOr
        | BinOp::Shl
        | BinOp::Shr
        | BinOp::RotL
        | BinOp::RotR
        | BinOp::ClMul => {
            if matches!(lhs, CanonType::Str) || matches!(rhs, CanonType::Str) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        format!("bitwise operator cannot be applied to `{lhs}` and `{rhs}`"),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError),
                );
                return CanonType::Any;
            }
            if matches!(
                lhs,
                CanonType::Bits(_) | CanonType::Word(_) | CanonType::Byte | CanonType::Bytes
            ) {
                lhs.clone()
            } else if matches!(
                rhs,
                CanonType::Bits(_) | CanonType::Word(_) | CanonType::Byte | CanonType::Bytes
            ) {
                rhs.clone()
            } else if lhs.is_concrete_numeric() && rhs.is_concrete_numeric() {
                CanonType::Int
            } else {
                CanonType::Any
            }
        }
        BinOp::Union | BinOp::Inter => {
            if matches!(lhs, CanonType::Set(_)) {
                lhs.clone()
            } else if matches!(rhs, CanonType::Set(_)) {
                rhs.clone()
            } else {
                CanonType::Any
            }
        }
        BinOp::Indist
        | BinOp::IndistComp
        | BinOp::IndistStat
        | BinOp::IndistPerf
        | BinOp::IsNotion => CanonType::Bool,
        BinOp::Tensor | BinOp::After => CanonType::Any,
    }
}

fn combine_numeric_types(lhs: &CanonType, rhs: &CanonType) -> CanonType {
    match (lhs, rhs) {
        (CanonType::Float, _) | (_, CanonType::Float) => CanonType::Float,
        (CanonType::Any, other) | (other, CanonType::Any) => other.clone(),
        (CanonType::ZMod(m), _) | (_, CanonType::ZMod(m)) => CanonType::ZMod(m.clone()),
        (CanonType::Field(m), _) | (_, CanonType::Field(m)) => CanonType::Field(m.clone()),
        (CanonType::Bits(w), _) | (_, CanonType::Bits(w)) => CanonType::Bits(*w),
        (CanonType::Word(w), _) | (_, CanonType::Word(w)) => CanonType::Word(*w),
        (CanonType::Byte, CanonType::Byte) => CanonType::Byte,
        (CanonType::Nat, CanonType::Nat) => CanonType::Nat,
        _ => CanonType::Int,
    }
}

fn check_call_arity(
    fname: &str,
    sig: &FnSig,
    args: &[CallArg],
    span: Span,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut pos_count = 0usize;
    let mut named_args: BTreeSet<&str> = BTreeSet::new();

    for a in args {
        if let Some(n) = &a.name {
            if !sig.params.iter().any(|(p, _, _)| p == n) {
                let valid_params: Vec<&str> =
                    sig.params.iter().map(|(p, _, _)| p.as_str()).collect();
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_ARITY_MISMATCH",
                        OvenVerdict::Raw,
                        a.value.span,
                        format!(
                            "call to `{fname}` passes unknown named argument `{n}` (expected parameters: [{}])",
                            valid_params.join(", ")
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!(
                        "Use one of the declared parameter names for `{fname}`: [{}].",
                        valid_params.join(", ")
                    )),
                );
                return;
            }
            named_args.insert(n.as_str());
        } else {
            pos_count += 1;
        }
    }

    if pos_count > sig.max_arity() {
        diags.push(
            DiagnosticEnvelope::error(
                "E_TYPE_ARITY_MISMATCH",
                OvenVerdict::Raw,
                span,
                format!(
                    "call to `{fname}` supplies {pos_count} positional argument(s), but `{fname}` accepts at most {}",
                    sig.max_arity()
                ),
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair(format!(
                "Pass at most {} argument(s) to `{fname}`.",
                sig.max_arity()
            )),
        );
        return;
    }

    let missing: Vec<&str> = sig
        .params
        .iter()
        .enumerate()
        .filter(|(idx, (pname, _, has_default))| {
            *idx >= pos_count && !named_args.contains(pname.as_str()) && !*has_default
        })
        .map(|(_, (pname, _, _))| pname.as_str())
        .collect();

    if !missing.is_empty() {
        diags.push(
            DiagnosticEnvelope::error(
                "E_TYPE_ARITY_MISMATCH",
                OvenVerdict::Raw,
                span,
                format!(
                    "call to `{fname}` is missing required argument(s) [{}] (expected at least {}, got {})",
                    missing.join(", "),
                    sig.min_arity(),
                    args.len()
                ),
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair(format!(
                "Supply the missing argument(s) [{}] when calling `{fname}`.",
                missing.join(", ")
            )),
        );
    }
}

fn infer_builtin_call_ret(callee: &Expr) -> CanonType {
    match callee_base_name(callee) {
        Some("len" | "bit_len" | "bitlen" | "popcount") => CanonType::Nat,
        Some("int" | "gcd" | "lcm" | "totient" | "mod_inv" | "mod_pow" | "crt" | "abs" | "from_bytes_be" | "from_bytes_le") => {
            CanonType::Int
        }
        Some("float" | "tvd" | "entropy" | "shannon_entropy" | "min_entropy") => CanonType::Float,
        Some("str") => CanonType::Str,
        Some("is_prime" | "is_primitive_root" | "is_subset" | "is_superset") => CanonType::Bool,
        Some("Byte") => CanonType::Byte,
        Some("bytes" | "to_bytes_be" | "to_bytes_le" | "xor_bytes" | "pad_pkcs7" | "unpad_pkcs7" | "pad_10star" | "transcript_encode" | "SHA256" | "SHA3_256" | "HMAC_SHA256" | "BLAKE3") => {
            CanonType::Bytes
        }
        Some("Hex") => match callee {
            Expr::Field { field, .. } if field == "encode" => CanonType::Str,
            _ => CanonType::Bytes,
        },
        Some("Utf8") => match callee {
            Expr::Field { field, .. } if field == "decode" => CanonType::Str,
            _ => CanonType::Bytes,
        },
        Some("Alpha26") => match callee {
            Expr::Field { field, .. } if field == "decode" => CanonType::Str,
            _ => CanonType::Array(Box::new(CanonType::ZMod(ModSpec::Const(26))), None),
        },
        _ => CanonType::Any,
    }
}

// ---------------------------------------------------------------------------
// 20. Wave 3 Scheme & Module Static Checks, D1 `impl` Warning, and Non-Callable Calls
//     (W_IMPL_IGNORED, E_SCHEME_UNKNOWN_KIND, W_SCHEME_SHADOWS_STDLIB,
//      E_SCHEME_INSTANTIATION_UNSUPPORTED, E_MODULE_INSTANTIATION_UNSUPPORTED,
//      E_CALL_NON_CALLABLE)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ContainerKind {
    Scheme,
    FunctorScheme { arity: usize },
    Module,
    Sketch,
}

#[derive(Default, Clone)]
struct CallCheckScope {
    /// Declared `scheme` and `module` names visible in the current lexical scope.
    containers: BTreeMap<String, ContainerKind>,
    /// Direct child `scheme` and `module` members of modules visible in scope (e.g. `M.Shift`).
    module_members: BTreeMap<String, BTreeMap<String, ContainerKind>>,
    /// Declared `algebra` and `sbox` names (and validated `scheme` aliases) visible in scope.
    alias_targets: BTreeSet<String>,
    /// Direct child `algebra` and `sbox` members of modules visible in scope (e.g. `M.G`).
    module_alias_targets: BTreeMap<String, BTreeSet<String>>,
    /// Declared `fn` names visible in the current scope (so local functions shadow stdlib names
    /// when validating `scheme Alias = ...` targets).
    fn_names: BTreeSet<String>,
    /// True while checking declarations directly inside a `TopDecl::Scheme` body, where
    /// `TopDecl::SchemeAlias` represents derived members like `decrypt = encrypt^-1` or `n = 128`.
    in_scheme_body: bool,
    /// True while checking protocol bodies, where `diff(l, r)` is a trace-equivalence
    /// bi-term annotation rather than the deprecated set-difference alias.
    in_protocol: bool,
}

fn expr_dotted_path(expr: &Expr) -> Option<Vec<String>> {
    match expr {
        Expr::Ident(s) => Some(vec![s.clone()]),
        Expr::Field { base, field } => {
            let mut path = expr_dotted_path(&base.node)?;
            path.push(field.clone());
            Some(path)
        }
        _ => None,
    }
}

fn is_valid_scheme_alias_target_expr(expr: &Expr, scope: &CallCheckScope) -> bool {
    let target = match expr {
        Expr::Call { callee, .. } => &callee.node,
        other => other,
    };
    let Some(path) = expr_dotted_path(target) else {
        return false;
    };
    if path.len() == 1 {
        let name = &path[0];
        if scope.containers.contains_key(name) || scope.alias_targets.contains(name) {
            return true;
        }
        if scope.fn_names.contains(name) {
            return false;
        }
        return crate::primitives::lookup_primitive_or_alias(name).is_some()
            || crate::primitives::lookup_primitive_meta(name).is_some();
    }
    if path.len() == 2 {
        let (mod_name, member) = (&path[0], &path[1]);
        if scope
            .module_members
            .get(mod_name)
            .is_some_and(|m| m.contains_key(member))
            || scope
                .module_alias_targets
                .get(mod_name)
                .is_some_and(|m| m.contains(member))
        {
            return true;
        }
    }
    let joined = path.join(".");
    crate::primitives::lookup_primitive_or_alias(&joined).is_some()
        || crate::primitives::lookup_primitive_meta(&joined).is_some()
}

const VALID_SCHEME_KIND_SUGGESTIONS: &[&str] = &[
    "SymEnc", "PKE", "KEM", "Sig", "MAC", "Hash", "Codec", "BlockCipher", "Aead",
];

fn is_valid_scheme_kind(kind: &str) -> bool {
    proofoven_syntax::keywords::is_scheme_kind(kind) || matches!(kind, "Aead" | "AEAD")
}

fn is_scheme_kind_type_expr(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { path, args } if args.is_empty() && path.len() == 1 => {
            is_valid_scheme_kind(&path[0])
        }
        _ => false,
    }
}

fn is_functor_scheme_params(params: &[Param]) -> bool {
    !params.is_empty()
        && params
            .iter()
            .all(|p| !p.is_secparam && p.ty.as_ref().is_some_and(is_scheme_kind_type_expr))
}

fn non_callable_literal_kind(expr: &Expr) -> Option<&'static str> {
    match expr {
        Expr::Int(_) => Some("integer"),
        Expr::BigInt(_) => Some("bigint"),
        Expr::Float(_) => Some("float"),
        Expr::Bool(_) => Some("boolean"),
        Expr::Str(_) => Some("string"),
        Expr::Bits { .. } => Some("bitvector"),
        Expr::HexBytes(_) => Some("hex bytes"),
        Expr::List(_) => Some("list"),
        Expr::Set(_) => Some("set"),
        Expr::Tuple(_) => Some("tuple"),
        Expr::Map(_) => Some("map"),
        _ => None,
    }
}

fn check_schemes_impls_and_calls(ir: &TypedIr, diags: &mut Vec<DiagnosticEnvelope>) {
    let base_scope = CallCheckScope::default();
    check_decls_schemes_impls_and_calls(&ir.ast.items, &base_scope, true, diags);
}

fn collect_direct_containers(
    items: &[Spanned<TopDecl>],
    scope: &mut CallCheckScope,
) {
    let mut pending_aliases: Vec<(&str, &Expr)> = Vec::new();
    for item in items {
        match &item.node {
            TopDecl::Scheme { name, params, .. } => {
                let kind = if is_functor_scheme_params(params) {
                    ContainerKind::FunctorScheme {
                        arity: params.len(),
                    }
                } else {
                    ContainerKind::Scheme
                };
                scope.containers.insert(name.clone(), kind);
                scope.alias_targets.remove(name);
                scope.fn_names.remove(name);
            }
            TopDecl::Module { name, body, .. } => {
                scope.containers.insert(name.clone(), ContainerKind::Module);
                scope.alias_targets.remove(name);
                scope.fn_names.remove(name);
                let mut members = BTreeMap::new();
                let mut m_alias_targets = BTreeSet::new();
                for sub in body {
                    match &sub.node {
                        TopDecl::Scheme {
                            name: sname,
                            params: sparams,
                            ..
                        } => {
                            let kind = if is_functor_scheme_params(sparams) {
                                ContainerKind::FunctorScheme {
                                    arity: sparams.len(),
                                }
                            } else {
                                ContainerKind::Scheme
                            };
                            members.insert(sname.clone(), kind);
                        }
                        TopDecl::Module { name: mname, .. } => {
                            members.insert(mname.clone(), ContainerKind::Module);
                        }
                        TopDecl::Sketch { name: skname, .. } => {
                            members.insert(skname.clone(), ContainerKind::Sketch);
                        }
                        TopDecl::Algebra { name: aname, .. }
                        | TopDecl::SBox { name: aname, .. } => {
                            m_alias_targets.insert(aname.clone());
                        }
                        _ => {}
                    }
                }
                if !members.is_empty() {
                    scope.module_members.insert(name.clone(), members);
                }
                if !m_alias_targets.is_empty() {
                    scope
                        .module_alias_targets
                        .insert(name.clone(), m_alias_targets);
                }
            }
            TopDecl::Sketch { name, .. } => {
                scope.containers.insert(name.clone(), ContainerKind::Sketch);
                scope.alias_targets.remove(name);
                scope.fn_names.remove(name);
            }
            TopDecl::Algebra { name, .. } | TopDecl::SBox { name, .. } => {
                scope.containers.remove(name);
                scope.fn_names.remove(name);
                scope.alias_targets.insert(name.clone());
            }
            TopDecl::Fn { name, .. } => {
                scope.containers.remove(name);
                scope.alias_targets.remove(name);
                scope.fn_names.insert(name.clone());
            }
            TopDecl::SchemeAlias { name, value, .. } => {
                scope.containers.remove(name);
                scope.alias_targets.remove(name);
                scope.fn_names.remove(name);
                if !scope.in_scheme_body {
                    pending_aliases.push((name.as_str(), &value.node));
                }
            }
            TopDecl::Const { name, .. }
            | TopDecl::Struct { name, .. }
            | TopDecl::Enum { name, .. }
            | TopDecl::Oracle { name, .. }
            | TopDecl::Stub { name, .. }
            | TopDecl::Protocol { name, .. }
            | TopDecl::Functionality { name, .. } => {
                // Non-container declaration in this scope shadows an outer container of the same name.
                scope.containers.remove(name);
                scope.alias_targets.remove(name);
                scope.fn_names.remove(name);
            }
            _ => {}
        }
    }
    if !scope.in_scheme_body && !pending_aliases.is_empty() {
        loop {
            let mut progress = false;
            pending_aliases.retain(|(name, value)| {
                if is_valid_scheme_alias_target_expr(value, scope) {
                    scope.alias_targets.insert((*name).to_string());
                    progress = true;
                    false
                } else {
                    true
                }
            });
            if !progress {
                break;
            }
        }
    }
}

fn check_decls_schemes_impls_and_calls(
    items: &[Spanned<TopDecl>],
    outer_scope: &CallCheckScope,
    is_top_level: bool,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut scope = outer_scope.clone();
    collect_direct_containers(items, &mut scope);
    let mut top_locals = BTreeSet::new();

    for item in items {
        match &item.node {
            TopDecl::Impl { path, .. } => {
                let target_label = if path.is_empty() {
                    "impl".to_string()
                } else {
                    format!("impl {}", path.join("."))
                };
                diags.push(
                    DiagnosticEnvelope::warning(
                        "W_IMPL_IGNORED",
                        item.span,
                        format!(
                            "`{target_label}` block is ignored: `impl` bodies are no longer lowered into bare top-level functions"
                        ),
                    )
                    .with_repair(
                        "Move methods into a `scheme` or `module` declaration instead of using `impl`.",
                    ),
                );
            }
            TopDecl::Scheme {
                name,
                params,
                kinds,
                bounds,
                body,
                ..
            } => {
                // Validate declared kinds and legacy `: Bound` entries against built-in scheme kinds.
                let valid_list = proofoven_syntax::keywords::SCHEME_KINDS.join(", ");
                for kind in kinds.iter().chain(bounds.iter()) {
                    if !is_valid_scheme_kind(kind) {
                        let sug = closest_match_in_slice(kind, VALID_SCHEME_KIND_SUGGESTIONS);
                        let msg = match sug {
                            Some(s) => format!(
                                "unknown scheme kind '{kind}' on scheme '{name}' (did you mean '{s}'?); valid kinds are: {valid_list}"
                            ),
                            None => format!(
                                "unknown scheme kind '{kind}' on scheme '{name}'; valid kinds are: {valid_list}"
                            ),
                        };
                        let mut d = DiagnosticEnvelope::error(
                            "E_SCHEME_UNKNOWN_KIND",
                            OvenVerdict::Raw,
                            item.span,
                            msg,
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError);
                        if let Some(s) = sug {
                            d = d.with_repair(format!("Replace unknown scheme kind '{kind}' with '{s}'."));
                        } else {
                            d = d.with_repair(format!(
                                "Use a built-in scheme kind ({valid_list}) or omit the `is` clause for inferred mode."
                            ));
                        }
                        diags.push(d);
                    }
                }

                // Warn when a user scheme shadows a stdlib primitive.
                if let Some(prim) = crate::primitives::lookup_primitive_or_alias(name) {
                    diags.push(
                        DiagnosticEnvelope::warning(
                            "W_SCHEME_SHADOWS_STDLIB",
                            item.span,
                            format!(
                                "user-defined scheme '{name}' shadows stdlib primitive '{}'",
                                prim.name
                            ),
                        )
                        .with_repair(format!(
                            "Rename scheme '{name}' if shadowing stdlib '{}' was unintentional, or keep it knowing the local scheme takes precedence in this file.",
                            prim.name
                        )),
                    );
                }

                let mut child_scope = scope.clone();
                child_scope.in_scheme_body = true;
                let mut param_locals = BTreeSet::new();
                for p in params {
                    if let Some(def) = &p.default {
                        check_calls_in_expr(&def.node, def.span, &child_scope, &param_locals, diags);
                    }
                    child_scope.containers.remove(&p.name);
                    child_scope.alias_targets.remove(&p.name);
                    param_locals.insert(p.name.clone());
                }
                check_decls_schemes_impls_and_calls(body, &child_scope, false, diags);
            }
            TopDecl::Module { params, body, .. } | TopDecl::Algebra { params, body, .. } => {
                let mut child_scope = scope.clone();
                child_scope.in_scheme_body = false;
                let mut param_locals = BTreeSet::new();
                for p in params {
                    if let Some(def) = &p.default {
                        check_calls_in_expr(&def.node, def.span, &child_scope, &param_locals, diags);
                    }
                    child_scope.containers.remove(&p.name);
                    child_scope.alias_targets.remove(&p.name);
                    param_locals.insert(p.name.clone());
                }
                check_decls_schemes_impls_and_calls(body, &child_scope, false, diags);
            }
            TopDecl::Const { value, .. } => {
                let empty = BTreeSet::new();
                check_calls_in_expr(&value.node, value.span, &scope, &empty, diags);
            }
            TopDecl::SchemeAlias { name, value, .. } => {
                if !scope.in_scheme_body
                    && !is_valid_scheme_alias_target_expr(&value.node, &scope)
                {
                    let target_desc = match &value.node {
                        Expr::Call { callee, .. } => expr_dotted_path(&callee.node)
                            .map(|p| p.join("."))
                            .unwrap_or_else(|| "expression".to_string()),
                        other => expr_dotted_path(other)
                            .map(|p| p.join("."))
                            .unwrap_or_else(|| "expression".to_string()),
                    };
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_MISMATCH",
                            OvenVerdict::Raw,
                            value.span,
                            format!(
                                "scheme alias '{name}' target '{target_desc}' does not resolve to a declared scheme, module, algebra, sbox, or stdlib primitive"
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(format!(
                            "Point `scheme {name} = ...` to a declared `scheme`, `module`, `algebra`, `sbox`, or known stdlib primitive/scheme."
                        )),
                    );
                }
                let empty = BTreeSet::new();
                check_calls_in_expr(&value.node, value.span, &scope, &empty, diags);
            }
            TopDecl::Fn { name, params, body, .. } => {
                if is_top_level
                    && let Some(prim) = crate::primitives::lookup_primitive_or_alias(name)
                {
                    diags.push(
                        DiagnosticEnvelope::warning(
                            "W_SCHEME_SHADOWS_STDLIB",
                            item.span,
                            format!(
                                "user-defined function '{name}' shadows stdlib primitive '{}'",
                                prim.name
                            ),
                        )
                        .with_repair(format!(
                            "Rename function '{name}' if shadowing stdlib '{}' was unintentional, or keep it knowing the local function takes precedence in this file.",
                            prim.name
                        )),
                    );
                }
                let mut locals = BTreeSet::new();
                for p in params {
                    if let Some(def) = &p.default {
                        check_calls_in_expr(&def.node, def.span, &scope, &locals, diags);
                    }
                    locals.insert(p.name.clone());
                }
                check_calls_in_stmts(body, &scope, &mut locals, diags);
            }
            TopDecl::SBox { param, table, body, .. } => {
                let mut locals = BTreeSet::new();
                locals.insert(param.name.clone());
                if let Some(tbl) = table {
                    for e in tbl {
                        check_calls_in_expr(&e.node, e.span, &scope, &locals, diags);
                    }
                }
                check_calls_in_stmts(body, &scope, &mut locals, diags);
            }
            TopDecl::Oracle { params, body, .. } => {
                let mut locals = BTreeSet::new();
                for p in params {
                    locals.insert(p.name.clone());
                }
                check_calls_in_stmts(body, &scope, &mut locals, diags);
            }
            TopDecl::Stub { constraints, body, .. } => {
                let mut locals = BTreeSet::new();
                for law in &constraints.laws {
                    check_calls_in_expr(&law.expr.node, law.expr.span, &scope, &locals, diags);
                }
                check_calls_in_stmts(body, &scope, &mut locals, diags);
            }
            TopDecl::Assumption { params, body, games, .. } => {
                let mut locals = BTreeSet::new();
                for p in params {
                    if let Some(def) = &p.default {
                        check_calls_in_expr(&def.node, def.span, &scope, &locals, diags);
                    }
                    locals.insert(p.name.clone());
                }
                check_calls_in_stmts(body, &scope, &mut locals, diags);
                check_decls_schemes_impls_and_calls(games, &scope, false, diags);
            }
            TopDecl::Reduction { params, assumption, body, methods, .. } => {
                let mut child_scope = scope.clone();
                let mut locals = BTreeSet::new();
                for p in params {
                    if let Some(def) = &p.default {
                        check_calls_in_expr(&def.node, def.span, &child_scope, &locals, diags);
                    }
                    child_scope.containers.remove(&p.name);
                    locals.insert(p.name.clone());
                }
                if let Some(a) = assumption {
                    check_calls_in_expr(&a.node, a.span, &child_scope, &locals, diags);
                }
                check_calls_in_stmts(body, &child_scope, &mut locals, diags);
                if !methods.is_empty() {
                    check_decls_schemes_impls_and_calls(methods, &child_scope, false, diags);
                }
            }
            TopDecl::Protocol {
                requires,
                assuming,
                oracles,
                body,
                ..
            } => {
                let mut locals = BTreeSet::new();
                for r in requires {
                    check_calls_in_expr(&r.node, r.span, &scope, &locals, diags);
                }
                for a in assuming {
                    check_calls_in_expr(&a.node, a.span, &scope, &locals, diags);
                }
                for (_, o) in oracles {
                    check_calls_in_expr(&o.node, o.span, &scope, &locals, diags);
                }
                let mut proto_scope = scope.clone();
                proto_scope.in_protocol = true;
                check_calls_in_proto_stmts(body, &proto_scope, &mut locals, diags);
            }
            TopDecl::Functionality { state, body, .. } => {
                let mut locals = BTreeSet::new();
                for (sname, e) in state {
                    check_calls_in_expr(&e.node, e.span, &scope, &locals, diags);
                    locals.insert(sname.clone());
                }
                let mut proto_scope = scope.clone();
                proto_scope.in_protocol = true;
                check_calls_in_proto_stmts(body, &proto_scope, &mut locals, diags);
            }
            TopDecl::ZkTx {
                public_params,
                private_params,
                state,
                requires,
                ..
            } => {
                let mut locals = BTreeSet::new();
                for p in public_params.iter().chain(private_params.iter()) {
                    locals.insert(p.name.clone());
                }
                for (sname, e) in state {
                    check_calls_in_expr(&e.node, e.span, &scope, &locals, diags);
                    locals.insert(sname.clone());
                }
                check_calls_in_stmts(requires, &scope, &mut locals, diags);
            }
            TopDecl::Game { patches, body, .. } => {
                let mut locals = BTreeSet::new();
                for p in patches {
                    match &p.node {
                        GamePatch::Replace { target, replacement } => {
                            check_calls_in_expr(&target.node, target.span, &scope, &locals, diags);
                            check_calls_in_expr(
                                &replacement.node,
                                replacement.span,
                                &scope,
                                &locals,
                                diags,
                            );
                        }
                        GamePatch::OnHandler { guard, body, .. } => {
                            let mut hlocals = locals.clone();
                            if let Some(g) = guard {
                                check_calls_in_expr(&g.node, g.span, &scope, &hlocals, diags);
                            }
                            check_calls_in_stmts(body, &scope, &mut hlocals, diags);
                        }
                        GamePatch::Stmt(s) => {
                            check_calls_in_stmt(s, p.span, &scope, &mut locals, diags);
                        }
                    }
                }
                check_calls_in_stmts(body, &scope, &mut locals, diags);
            }
            TopDecl::Scenario { attacks, steps, expects, .. } => {
                let mut locals = BTreeSet::new();
                for atk in attacks {
                    let mut alocals = locals.clone();
                    check_calls_in_stmts(&atk.node.body, &scope, &mut alocals, diags);
                }
                check_calls_in_stmts(steps, &scope, &mut locals, diags);
                for e in expects {
                    check_calls_in_expr(&e.node, e.span, &scope, &locals, diags);
                }
            }
            TopDecl::Test { body, .. }
            | TopDecl::Property { body, .. }
            | TopDecl::Bench { body, .. }
            | TopDecl::Simulator { body, .. }
            | TopDecl::Detector { body, .. }
            | TopDecl::AttackModel { body, .. }
            | TopDecl::Refine { body, .. } => {
                let mut locals = BTreeSet::new();
                check_calls_in_stmts(body, &scope, &mut locals, diags);
            }
            TopDecl::Theorem { proof, refine, .. } => {
                check_calls_in_proof(proof, &scope, diags);
                let mut locals = BTreeSet::new();
                check_calls_in_stmts(refine, &scope, &mut locals, diags);
            }
            TopDecl::Lemma { proof, .. } => {
                check_calls_in_proof(proof, &scope, diags);
            }
            TopDecl::Stmt(stmt) => {
                check_calls_in_stmt(stmt, item.span, &scope, &mut top_locals, diags);
            }
            TopDecl::Level(_)
            | TopDecl::Import(_)
            | TopDecl::SecParam { .. }
            | TopDecl::TypeAlias { .. }
            | TopDecl::Struct { .. }
            | TopDecl::Enum { .. }
            | TopDecl::Sketch { .. } => {}
        }
    }
}

fn check_calls_in_proof(
    items: &[Spanned<ProofItem>],
    scope: &CallCheckScope,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for item in items {
        match &item.node {
            ProofItem::Case { body, .. } => check_calls_in_proof(body, scope, diags),
            ProofItem::Game { patches, body, .. } => {
                let mut locals = BTreeSet::new();
                for p in patches {
                    match &p.node {
                        GamePatch::Replace { target, replacement } => {
                            check_calls_in_expr(&target.node, target.span, scope, &locals, diags);
                            check_calls_in_expr(
                                &replacement.node,
                                replacement.span,
                                scope,
                                &locals,
                                diags,
                            );
                        }
                        GamePatch::OnHandler { guard, body, .. } => {
                            let mut hlocals = locals.clone();
                            if let Some(g) = guard {
                                check_calls_in_expr(&g.node, g.span, scope, &hlocals, diags);
                            }
                            check_calls_in_stmts(body, scope, &mut hlocals, diags);
                        }
                        GamePatch::Stmt(s) => {
                            check_calls_in_stmt(s, p.span, scope, &mut locals, diags);
                        }
                    }
                }
                check_calls_in_stmts(body, scope, &mut locals, diags);
            }
            ProofItem::Stmt(s) => {
                let mut locals = BTreeSet::new();
                check_calls_in_stmt(s, item.span, scope, &mut locals, diags);
            }
            _ => {}
        }
    }
}

fn check_calls_in_proto_stmts(
    stmts: &[Spanned<ProtoStmt>],
    scope: &CallCheckScope,
    locals: &mut BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for item in stmts {
        match &item.node {
            ProtoStmt::State(fields) => {
                for (fname, e) in fields {
                    check_calls_in_expr(&e.node, e.span, scope, locals, diags);
                    locals.insert(fname.clone());
                }
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                check_calls_in_proto_stmts(body, scope, locals, diags);
            }
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                let mut inner = locals.clone();
                check_calls_in_stmts(body, scope, &mut inner, diags);
            }
            ProtoStmt::SendArrow { msg, .. } => {
                check_calls_in_expr(&msg.node, msg.span, scope, locals, diags);
            }
            ProtoStmt::Stmt(s) => check_calls_in_stmt(s, item.span, scope, locals, diags),
        }
    }
}

fn check_calls_in_stmts(
    stmts: &[Spanned<Stmt>],
    scope: &CallCheckScope,
    locals: &mut BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for s in stmts {
        check_calls_in_stmt(&s.node, s.span, scope, locals, diags);
    }
}

fn check_calls_in_stmt(
    stmt: &Stmt,
    _span: Span,
    scope: &CallCheckScope,
    locals: &mut BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match stmt {
        Stmt::Assign { pattern, value, .. } => {
            check_calls_in_expr(&value.node, value.span, scope, locals, diags);
            collect_pattern_bound_names(pattern, locals);
        }
        Stmt::Sample { pattern, dist } => {
            check_calls_in_expr(&dist.node, dist.span, scope, locals, diags);
            collect_pattern_bound_names(pattern, locals);
        }
        Stmt::Recv { pattern, source, .. } => {
            check_calls_in_expr(&source.node, source.span, scope, locals, diags);
            collect_pattern_bound_names(pattern, locals);
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            check_calls_in_expr(&cond.node, cond.span, scope, locals, diags);
        }
        Stmt::Print(xs) | Stmt::Log(xs) => {
            for x in xs {
                check_calls_in_expr(&x.node, x.span, scope, locals, diags);
            }
        }
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
            check_calls_in_expr(&e.node, e.span, scope, locals, diags);
        }
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            check_calls_in_expr(&msg.node, msg.span, scope, locals, diags);
        }
        Stmt::Leak(args) | Stmt::Plot { args } => {
            for a in args {
                check_calls_in_expr(&a.value.node, a.value.span, scope, locals, diags);
            }
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
            check_calls_in_expr(&e.node, e.span, scope, locals, diags);
        }
        Stmt::For { var, iter, body } => {
            check_calls_in_expr(&iter.node, iter.span, scope, locals, diags);
            let mut inner = locals.clone();
            collect_pattern_bound_names(var, &mut inner);
            check_calls_in_stmts(body, scope, &mut inner, diags);
        }
        Stmt::While { cond, expected_iters, body } => {
            check_calls_in_expr(&cond.node, cond.span, scope, locals, diags);
            if let Some(ei) = expected_iters {
                check_calls_in_expr(&ei.node, ei.span, scope, locals, diags);
            }
            let mut inner = locals.clone();
            check_calls_in_stmts(body, scope, &mut inner, diags);
        }
        Stmt::Loop { body } => {
            let mut inner = locals.clone();
            check_calls_in_stmts(body, scope, &mut inner, diags);
        }
        Stmt::If { cond, then_branch, else_branch } => {
            check_calls_in_expr(&cond.node, cond.span, scope, locals, diags);
            let mut then_locals = locals.clone();
            check_calls_in_stmts(then_branch, scope, &mut then_locals, diags);
            if let Some(eb) = else_branch {
                let mut else_locals = locals.clone();
                check_calls_in_stmts(eb, scope, &mut else_locals, diags);
            }
        }
        Stmt::Match { scrutinee, arms } => {
            check_calls_in_expr(&scrutinee.node, scrutinee.span, scope, locals, diags);
            for (pat, body) in arms {
                let mut arm_locals = locals.clone();
                collect_pattern_bound_names(pat, &mut arm_locals);
                check_calls_in_stmts(body, scope, &mut arm_locals, diags);
            }
        }
        Stmt::StepRound { round } => {
            check_calls_in_expr(&round.node, round.span, scope, locals, diags);
        }
        Stmt::Time { expr, iters, .. } => {
            check_calls_in_expr(&expr.node, expr.span, scope, locals, diags);
            if let Some(it) = iters {
                check_calls_in_expr(&it.node, it.span, scope, locals, diags);
            }
        }
        Stmt::BigO { target, vary } => {
            check_calls_in_expr(&target.node, target.span, scope, locals, diags);
            for (_, v) in vary {
                check_calls_in_expr(&v.node, v.span, scope, locals, diags);
            }
        }
        Stmt::Return(None) | Stmt::Break(None) | Stmt::Continue | Stmt::Abort(_) => {}
    }
}

fn stdlib_callee_path(callee: &Expr) -> Option<Vec<String>> {
    match callee {
        Expr::Ident(name) => Some(vec![name.clone()]),
        Expr::Field { base, field } => {
            let mut path = stdlib_callee_path(&base.node)?;
            path.push(field.clone());
            Some(path)
        }
        _ => None,
    }
}

fn lookup_stdlib_arg_order_for_path(
    path: &[String],
) -> Option<&'static crate::stdlib_api::StdlibArgOrderSpec> {
    if path.is_empty() {
        return None;
    }
    let full = path.join(".");
    if let Some(spec) = crate::stdlib_api::lookup_arg_order(&full) {
        return Some(spec);
    }
    if path.len() >= 2 {
        let last_two = format!("{}.{}", path[path.len() - 2], path[path.len() - 1]);
        if let Some(spec) = crate::stdlib_api::lookup_arg_order(&last_two) {
            return Some(spec);
        }
    }
    if path.len() == 1 {
        return crate::stdlib_api::lookup_arg_order(&path[0]);
    }
    None
}

fn check_stdlib_named_arity(
    spec: &crate::stdlib_api::StdlibArgOrderSpec,
    args: &[CallArg],
    span: Span,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut pos_count = 0usize;
    let mut bound: BTreeSet<&'static str> = BTreeSet::new();
    for a in args {
        if let Some(name) = &a.name {
            let Some(canonical) = crate::stdlib_api::canonical_named_param(spec, name) else {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_ARITY_MISMATCH",
                        OvenVerdict::Raw,
                        a.value.span,
                        format!(
                            "call to `{}` passes unknown named argument `{name}` (expected parameters: [{}])",
                            spec.canonical,
                            spec.params.join(", ")
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!(
                        "Use one of the canonical named arguments for `{}`: [{}].",
                        spec.canonical,
                        spec.params.join(", ")
                    )),
                );
                return;
            };
            if !bound.insert(canonical) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_ARITY_MISMATCH",
                        OvenVerdict::Raw,
                        a.value.span,
                        format!(
                            "call to `{}` passes a duplicate argument for parameter `{canonical}`",
                            spec.canonical
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!(
                        "Pass `{canonical}` only once to `{}`.",
                        spec.canonical
                    )),
                );
                return;
            }
        } else {
            if pos_count >= spec.params.len() {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_ARITY_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        format!(
                            "call to `{}` supplies too many positional arguments (expected at most {})",
                            spec.canonical,
                            spec.params.len()
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!(
                        "Pass at most {} argument(s) to `{}`.",
                        spec.params.len(),
                        spec.canonical
                    )),
                );
                return;
            }
            let p = spec.params[pos_count];
            if !bound.insert(p) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_ARITY_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        format!(
                            "call to `{}` passes parameter `{p}` both positionally and by name",
                            spec.canonical
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!(
                        "Pass `{p}` only once to `{}`.",
                        spec.canonical
                    )),
                );
                return;
            }
            pos_count += 1;
        }
    }
    let missing: Vec<&str> = spec
        .params
        .iter()
        .copied()
        .filter(|p| !bound.contains(p))
        .collect();
    if !missing.is_empty() {
        diags.push(
            DiagnosticEnvelope::error(
                "E_TYPE_ARITY_MISMATCH",
                OvenVerdict::Raw,
                span,
                format!(
                    "call to `{}` is missing required argument(s) [{}]",
                    spec.canonical,
                    missing.join(", ")
                ),
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair(format!(
                "Supply the missing argument(s) [{}] when calling `{}`.",
                missing.join(", "),
                spec.canonical
            )),
        );
    }
}

fn stdlib_callee_is_shadowed(
    path: &[String],
    scope: &CallCheckScope,
    locals: &BTreeSet<String>,
) -> bool {
    if path.is_empty() {
        return false;
    }
    if path.len() == 1 {
        return locals.contains(&path[0]);
    }
    let root = &path[0];
    if scope.containers.contains_key(root) || locals.contains(root) {
        return true;
    }
    if path.len() >= 3
        && scope
            .module_members
            .get(root)
            .is_some_and(|members| members.contains_key(&path[1]))
    {
        return true;
    }
    false
}

fn check_stdlib_arg_order_call(
    callee: &Spanned<Expr>,
    args: &[CallArg],
    span: Span,
    scope: &CallCheckScope,
    locals: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let Some(path) = stdlib_callee_path(&callee.node) else {
        return;
    };
    if stdlib_callee_is_shadowed(&path, scope, locals) {
        return;
    }
    let Some(spec) = lookup_stdlib_arg_order_for_path(&path) else {
        return;
    };
    let has_positional = args.iter().any(|a| a.name.is_none());
    if spec.mode == crate::stdlib_api::ArgOrderMode::AmbiguousPositional && has_positional {
        let fixit = spec
            .params
            .iter()
            .map(|p| format!("{p} = ..."))
            .collect::<Vec<_>>()
            .join(", ");
        let first_pos_span = args
            .iter()
            .find(|a| a.name.is_none())
            .map(|a| a.value.span)
            .unwrap_or(span);
        diags.push(
            DiagnosticEnvelope::error(
                "E_AMBIGUOUS_ARG_ORDER",
                OvenVerdict::Raw,
                first_pos_span,
                format!(
                    "`{}` positional arguments are ambiguous during the deprecation release; use named arguments",
                    spec.canonical
                ),
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair(format!(
                "Rewrite the call with explicit named arguments: `{}({})` (or run `python3 scripts/codemod_step8b.py --rule arg-order-8b`).",
                spec.canonical, fixit
            )),
        );
        return;
    }
    if args.iter().any(|a| a.name.is_some()) {
        check_stdlib_named_arity(spec, args, span, diags);
    }
}

fn check_stdlib_alias_call(
    callee: &Spanned<Expr>,
    span: Span,
    scope: &CallCheckScope,
    locals: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let Some(path) = stdlib_callee_path(&callee.node) else {
        return;
    };
    if stdlib_callee_is_shadowed(&path, scope, locals) {
        return;
    }
    let full = path.join(".");
    let Some(alias) = crate::stdlib_api::lookup_deprecated_alias_path(&full) else {
        return;
    };
    if alias.alias == "diff" && scope.in_protocol {
        return;
    }
    diags.push(
        DiagnosticEnvelope::warning(
            "W_DEPRECATED_ATTR",
            span,
            format!(
                "deprecated stdlib alias `{}` (use `{}`); this alias will be removed in a future release",
                alias.alias, alias.canonical
            ),
        )
        .with_repair(format!(
            "Replace `{}` with `{}`.",
            alias.alias, alias.canonical
        )),
    );
}

fn check_calls_in_expr(
    expr: &Expr,
    span: Span,
    scope: &CallCheckScope,
    locals: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match expr {
        Expr::Call { callee, using, args } => {
            check_stdlib_arg_order_call(callee, args, span, scope, locals, diags);
            check_stdlib_alias_call(callee, span, scope, locals, diags);
            if let Some(lit_kind) = non_callable_literal_kind(&callee.node) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_CALL_NON_CALLABLE",
                        OvenVerdict::Raw,
                        span,
                        format!(
                            "cannot call non-callable {lit_kind} literal `{}`",
                            format_expr(&callee.node)
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(
                        "Replace the callee with a declared function, scheme method, closure, or callable builtin.",
                    ),
                );
            } else {
                let container_hit: Option<(ContainerKind, String)> = match &callee.node {
                    Expr::Ident(name) if !locals.contains(name) => {
                        scope.containers.get(name).map(|k| (*k, name.clone()))
                    }
                    Expr::Field { base, field } => match &base.node {
                        Expr::Ident(mod_name) if !locals.contains(mod_name) => scope
                            .module_members
                            .get(mod_name)
                            .and_then(|m| m.get(field))
                            .map(|k| (*k, format!("{mod_name}.{field}"))),
                        _ => None,
                    },
                    _ => None,
                };
                match container_hit {
                    Some((ContainerKind::FunctorScheme { arity }, sname)) => {
                        if args.len() != arity {
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_SCHEME_FUNCTOR_ARITY",
                                    OvenVerdict::Raw,
                                    span,
                                    format!(
                                        "functor scheme `{sname}` expects {arity} scheme argument(s), got {}",
                                        args.len()
                                    ),
                                )
                                .with_cause(BurnCause::SyntaxOrTypeError)
                                .with_repair(format!(
                                    "Pass exactly {arity} scheme argument(s) to `{sname}(...)`."
                                )),
                            );
                        }
                    }
                    Some((ContainerKind::Scheme, sname)) => {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_SCHEME_INSTANTIATION_UNSUPPORTED",
                                OvenVerdict::Raw,
                                span,
                                format!(
                                    "parameterized scheme instantiation `{sname}(...)` is not yet supported"
                                ),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError)
                            .with_repair(format!(
                                "Access `{sname}.<method>(...)` directly using its default parameters, or declare a concrete specialized scheme."
                            )),
                        );
                    }
                    Some((ContainerKind::Module, mname)) => {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_MODULE_INSTANTIATION_UNSUPPORTED",
                                OvenVerdict::Raw,
                                span,
                                format!(
                                    "parameterized module instantiation `{mname}(...)` is not yet supported"
                                ),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError)
                            .with_repair(format!(
                                "Access `{mname}.<member>` directly using its default parameters, or define a concrete module."
                            )),
                        );
                    }
                    Some((ContainerKind::Sketch, sname)) => {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_CALL_NON_CALLABLE",
                                OvenVerdict::Raw,
                                span,
                                format!(
                                    "cannot call `sketch {sname}`: sketches are opaque placeholders with no implementation"
                                ),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError)
                            .with_repair(format!(
                                "Replace `sketch {sname}` with a concrete `fn {sname}(...)` definition before calling it."
                            )),
                        );
                    }
                    None => {}
                }
            }

            check_calls_in_expr(&callee.node, callee.span, scope, locals, diags);
            for (_, v) in using {
                check_calls_in_expr(&v.node, v.span, scope, locals, diags);
            }
            for a in args {
                check_calls_in_expr(&a.value.node, a.value.span, scope, locals, diags);
            }
        }
        Expr::Unary { expr: inner, .. }
        | Expr::InlineSample(inner)
        | Expr::Card(inner)
        | Expr::Prob(inner) => {
            check_calls_in_expr(&inner.node, inner.span, scope, locals, diags);
        }
        Expr::Binary { lhs, rhs, .. } => {
            check_calls_in_expr(&lhs.node, lhs.span, scope, locals, diags);
            check_calls_in_expr(&rhs.node, rhs.span, scope, locals, diags);
        }
        Expr::Field { base, .. } => {
            check_calls_in_expr(&base.node, base.span, scope, locals, diags);
        }
        Expr::Index { base, index } => {
            check_calls_in_expr(&base.node, base.span, scope, locals, diags);
            check_calls_in_expr(&index.node, index.span, scope, locals, diags);
        }
        Expr::Slice { base, start, end } => {
            check_calls_in_expr(&base.node, base.span, scope, locals, diags);
            if let Some(s) = start {
                check_calls_in_expr(&s.node, s.span, scope, locals, diags);
            }
            if let Some(e) = end {
                check_calls_in_expr(&e.node, e.span, scope, locals, diags);
            }
        }
        Expr::Range { start, end, .. } => {
            check_calls_in_expr(&start.node, start.span, scope, locals, diags);
            check_calls_in_expr(&end.node, end.span, scope, locals, diags);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                check_calls_in_expr(&x.node, x.span, scope, locals, diags);
            }
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                if !matches!(k.node, Expr::Ident(_)) {
                    check_calls_in_expr(&k.node, k.span, scope, locals, diags);
                }
                check_calls_in_expr(&v.node, v.span, scope, locals, diags);
            }
        }
        Expr::ListComp {
            elem,
            var,
            iter,
            filter,
        }
        | Expr::SetComp {
            elem,
            var,
            iter,
            filter,
        } => {
            check_calls_in_expr(&iter.node, iter.span, scope, locals, diags);
            let mut inner = locals.clone();
            collect_pattern_bound_names(var, &mut inner);
            if let Some(f) = filter {
                check_calls_in_expr(&f.node, f.span, scope, &inner, diags);
            }
            check_calls_in_expr(&elem.node, elem.span, scope, &inner, diags);
        }
        Expr::Lambda { params, body } => {
            let mut inner = locals.clone();
            for p in params {
                if let Some(def) = &p.default {
                    check_calls_in_expr(&def.node, def.span, scope, &inner, diags);
                }
                inner.insert(p.name.clone());
            }
            match body {
                LambdaBody::Expr(e) => {
                    check_calls_in_expr(&e.node, e.span, scope, &inner, diags);
                }
                LambdaBody::Block(stmts) => {
                    check_calls_in_stmts(stmts, scope, &mut inner, diags);
                }
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            check_calls_in_expr(&cond.node, cond.span, scope, locals, diags);
            check_calls_in_expr(&then_expr.node, then_expr.span, scope, locals, diags);
            check_calls_in_expr(&else_expr.node, else_expr.span, scope, locals, diags);
        }
        Expr::Realizes { proto, func } => {
            check_calls_in_expr(&proto.node, proto.span, scope, locals, diags);
            check_calls_in_expr(&func.node, func.span, scope, locals, diags);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            check_calls_in_expr(&construction.node, construction.span, scope, locals, diags);
            check_calls_in_expr(&ideal.node, ideal.span, scope, locals, diags);
            if let Some(sim) = simulator {
                check_calls_in_expr(&sim.node, sim.span, scope, locals, diags);
            }
        }
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_)
        | Expr::Ident(_) => {}
    }
}

// ---------------------------------------------------------------------------
// 21. Wave 4 Scheme Contract & Body Diagnostics (from `ir.schemes`)
// ---------------------------------------------------------------------------

fn emit_scheme_contract_diagnostics(ir: &TypedIr, diags: &mut Vec<DiagnosticEnvelope>) {
    for scheme in &ir.schemes {
        for finding in scheme
            .contract_diags
            .iter()
            .chain(scheme.body_warnings.iter())
        {
            let mut env = if finding.is_error {
                DiagnosticEnvelope::error(
                    finding.code.clone(),
                    OvenVerdict::Raw,
                    finding.span,
                    finding.message.clone(),
                )
                .with_cause(BurnCause::SyntaxOrTypeError)
            } else {
                DiagnosticEnvelope::warning(
                    finding.code.clone(),
                    finding.span,
                    finding.message.clone(),
                )
            };
            if !finding.repair.is_empty() {
                env = env.with_repair(finding.repair.clone());
            }
            diags.push(env);
        }
    }
}

// ---------------------------------------------------------------------------
// 23. Control-Flow Context & Declaration Well-Formedness (Spec 17 W5-D)
// ---------------------------------------------------------------------------

fn check_control_flow_in_decls(
    items: &[Spanned<TopDecl>],
    in_callable: bool,
    loop_depth: usize,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for item in items {
        match &item.node {
            TopDecl::Module { params, body, .. }
            | TopDecl::Scheme { params, body, .. }
            | TopDecl::Algebra { params, body, .. } => {
                for p in params {
                    if let Some(d) = &p.default {
                        check_control_flow_in_expr(&d.node, diags);
                    }
                }
                check_control_flow_in_decls(body, false, 0, diags);
            }
            TopDecl::Const { value, .. } | TopDecl::SchemeAlias { value, .. } => {
                check_control_flow_in_expr(&value.node, diags);
            }
            TopDecl::Fn { params, body, .. } => {
                for p in params {
                    if let Some(d) = &p.default {
                        check_control_flow_in_expr(&d.node, diags);
                    }
                }
                check_control_flow_in_stmts(body, true, 0, diags);
            }
            TopDecl::SBox { param, table, body, .. } => {
                if let Some(d) = &param.default {
                    check_control_flow_in_expr(&d.node, diags);
                }
                if let Some(tbl) = table {
                    for e in tbl {
                        check_control_flow_in_expr(&e.node, diags);
                    }
                }
                check_control_flow_in_stmts(body, true, 0, diags);
            }
            TopDecl::Reduction { body, methods, .. } => {
                check_control_flow_in_stmts(body, true, 0, diags);
                check_control_flow_in_decls(methods, true, 0, diags);
            }
            TopDecl::Assumption { body, games, .. } => {
                check_control_flow_in_stmts(body, true, 0, diags);
                check_control_flow_in_decls(games, true, 0, diags);
            }
            TopDecl::Game { patches, body, .. } => {
                for p in patches {
                    match &p.node {
                        GamePatch::Replace { target, replacement } => {
                            check_control_flow_in_expr(&target.node, diags);
                            check_control_flow_in_expr(&replacement.node, diags);
                        }
                        GamePatch::OnHandler { guard, body, .. } => {
                            if let Some(g) = guard {
                                check_control_flow_in_expr(&g.node, diags);
                            }
                            check_control_flow_in_stmts(body, true, 0, diags);
                        }
                        GamePatch::Stmt(s) => check_control_flow_in_stmt(s, p.span, true, 0, diags),
                    }
                }
                check_control_flow_in_stmts(body, true, 0, diags);
            }
            TopDecl::Protocol { body, .. } | TopDecl::Functionality { body, .. } => {
                check_control_flow_in_proto(body, diags);
            }
            TopDecl::Stub { body, .. }
            | TopDecl::Oracle { body, .. }
            | TopDecl::Simulator { body, .. }
            | TopDecl::Detector { body, .. }
            | TopDecl::AttackModel { body, .. }
            | TopDecl::Test { body, .. }
            | TopDecl::Property { body, .. }
            | TopDecl::Bench { body, .. }
            | TopDecl::Refine { body, .. } => {
                check_control_flow_in_stmts(body, true, 0, diags);
            }
            TopDecl::Scenario { steps, .. } => {
                check_control_flow_in_stmts(steps, false, 0, diags);
            }
            TopDecl::Stmt(st) => {
                check_control_flow_in_stmt(st, item.span, in_callable, loop_depth, diags);
            }
            _ => {}
        }
    }
}

fn check_control_flow_in_proto(body: &[Spanned<ProtoStmt>], diags: &mut Vec<DiagnosticEnvelope>) {
    for ps in body {
        match &ps.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => check_control_flow_in_proto(body, diags),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                check_control_flow_in_stmts(body, true, 0, diags);
            }
            ProtoStmt::State(inits) => {
                for (_, e) in inits {
                    check_control_flow_in_expr(&e.node, diags);
                }
            }
            ProtoStmt::SendArrow { msg, .. } => check_control_flow_in_expr(&msg.node, diags),
            ProtoStmt::Stmt(st) => check_control_flow_in_stmt(st, ps.span, true, 0, diags),
        }
    }
}

fn check_control_flow_in_stmts(
    stmts: &[Spanned<Stmt>],
    in_callable: bool,
    loop_depth: usize,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for s in stmts {
        check_control_flow_in_stmt(&s.node, s.span, in_callable, loop_depth, diags);
    }
}

fn check_control_flow_in_stmt(
    stmt: &Stmt,
    span: Span,
    in_callable: bool,
    loop_depth: usize,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match stmt {
        Stmt::Break(opt) => {
            if loop_depth == 0 {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        "`break` can only be used inside a loop (`for`, `while`, or `loop`)",
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair("Remove `break` or move it inside an enclosing loop."),
                );
            }
            if let Some(e) = opt {
                check_control_flow_in_expr(&e.node, diags);
            }
        }
        Stmt::Continue => {
            if loop_depth == 0 {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        "`continue` can only be used inside a loop (`for`, `while`, or `loop`)",
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair("Remove `continue` or move it inside an enclosing loop."),
                );
            }
        }
        Stmt::Return(opt) => {
            if !in_callable {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        "`return` can only be used inside a function or callable body",
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair("Move `return` inside a `fn`, game, or reduction body."),
                );
            }
            if let Some(e) = opt {
                check_control_flow_in_expr(&e.node, diags);
            }
        }
        Stmt::For { iter, body, .. } => {
            check_control_flow_in_expr(&iter.node, diags);
            check_control_flow_in_stmts(body, in_callable, loop_depth + 1, diags);
        }
        Stmt::While {
            cond,
            expected_iters,
            body,
        } => {
            check_control_flow_in_expr(&cond.node, diags);
            if let Some(ei) = expected_iters {
                check_control_flow_in_expr(&ei.node, diags);
            }
            check_control_flow_in_stmts(body, in_callable, loop_depth + 1, diags);
        }
        Stmt::Loop { body } => {
            check_control_flow_in_stmts(body, in_callable, loop_depth + 1, diags);
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            check_control_flow_in_expr(&cond.node, diags);
            check_control_flow_in_stmts(then_branch, in_callable, loop_depth, diags);
            if let Some(eb) = else_branch {
                check_control_flow_in_stmts(eb, in_callable, loop_depth, diags);
            }
        }
        Stmt::Match { scrutinee, arms } => {
            check_control_flow_in_expr(&scrutinee.node, diags);
            for (_, body) in arms {
                check_control_flow_in_stmts(body, in_callable, loop_depth, diags);
            }
        }
        Stmt::Assign { value, .. } => check_control_flow_in_expr(&value.node, diags),
        Stmt::Sample { dist, .. } => check_control_flow_in_expr(&dist.node, diags),
        Stmt::Recv { source, .. } => check_control_flow_in_expr(&source.node, diags),
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            check_control_flow_in_expr(&cond.node, diags);
        }
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
            check_control_flow_in_expr(&e.node, diags);
        }
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            check_control_flow_in_expr(&msg.node, diags);
        }
        Stmt::Print(xs) | Stmt::Log(xs) => {
            for x in xs {
                check_control_flow_in_expr(&x.node, diags);
            }
        }
        Stmt::Leak(args) | Stmt::Plot { args } => {
            for a in args {
                check_control_flow_in_expr(&a.value.node, diags);
            }
        }
        Stmt::StepRound { round } => check_control_flow_in_expr(&round.node, diags),
        Stmt::Time { expr, iters, .. } => {
            check_control_flow_in_expr(&expr.node, diags);
            if let Some(it) = iters {
                check_control_flow_in_expr(&it.node, diags);
            }
        }
        Stmt::BigO { target, vary } => {
            check_control_flow_in_expr(&target.node, diags);
            for (_, v) in vary {
                check_control_flow_in_expr(&v.node, diags);
            }
        }
        Stmt::Abort(_) => {}
    }
}

fn check_control_flow_in_expr(expr: &Expr, diags: &mut Vec<DiagnosticEnvelope>) {
    match expr {
        Expr::Lambda { params, body } => {
            for p in params {
                if let Some(d) = &p.default {
                    check_control_flow_in_expr(&d.node, diags);
                }
            }
            match body {
                LambdaBody::Expr(e) => check_control_flow_in_expr(&e.node, diags),
                LambdaBody::Block(stmts) => check_control_flow_in_stmts(stmts, true, 0, diags),
            }
        }
        Expr::Unary { expr: inner, .. }
        | Expr::InlineSample(inner)
        | Expr::Card(inner)
        | Expr::Prob(inner) => check_control_flow_in_expr(&inner.node, diags),
        Expr::Binary { lhs, rhs, .. } => {
            check_control_flow_in_expr(&lhs.node, diags);
            check_control_flow_in_expr(&rhs.node, diags);
        }
        Expr::Call { callee, using, args } => {
            check_control_flow_in_expr(&callee.node, diags);
            for (_, v) in using {
                check_control_flow_in_expr(&v.node, diags);
            }
            for a in args {
                check_control_flow_in_expr(&a.value.node, diags);
            }
        }
        Expr::Field { base, .. } => check_control_flow_in_expr(&base.node, diags),
        Expr::Index { base, index } => {
            check_control_flow_in_expr(&base.node, diags);
            check_control_flow_in_expr(&index.node, diags);
        }
        Expr::Slice { base, start, end } => {
            check_control_flow_in_expr(&base.node, diags);
            if let Some(s) = start {
                check_control_flow_in_expr(&s.node, diags);
            }
            if let Some(e) = end {
                check_control_flow_in_expr(&e.node, diags);
            }
        }
        Expr::Range { start, end, .. } => {
            check_control_flow_in_expr(&start.node, diags);
            check_control_flow_in_expr(&end.node, diags);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                check_control_flow_in_expr(&x.node, diags);
            }
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                check_control_flow_in_expr(&k.node, diags);
                check_control_flow_in_expr(&v.node, diags);
            }
        }
        Expr::ListComp { elem, iter, filter, .. }
        | Expr::SetComp { elem, iter, filter, .. } => {
            check_control_flow_in_expr(&iter.node, diags);
            if let Some(f) = filter {
                check_control_flow_in_expr(&f.node, diags);
            }
            check_control_flow_in_expr(&elem.node, diags);
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            check_control_flow_in_expr(&cond.node, diags);
            check_control_flow_in_expr(&then_expr.node, diags);
            check_control_flow_in_expr(&else_expr.node, diags);
        }
        Expr::Realizes { proto, func } => {
            check_control_flow_in_expr(&proto.node, diags);
            check_control_flow_in_expr(&func.node, diags);
        }
        Expr::Indiff { construction, ideal, simulator } => {
            check_control_flow_in_expr(&construction.node, diags);
            check_control_flow_in_expr(&ideal.node, diags);
            if let Some(s) = simulator {
                check_control_flow_in_expr(&s.node, diags);
            }
        }
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_)
        | Expr::Ident(_) => {}
    }
}

fn is_builtin_type_name(name: &str) -> bool {
    if matches!(
        name,
        "Int"
            | "int"
            | "Nat"
            | "nat"
            | "UInt"
            | "usize"
            | "Bool"
            | "bool"
            | "Str"
            | "String"
            | "str"
            | "Float"
            | "Real"
            | "f64"
            | "Prob"
            | "Byte"
            | "u8"
            | "Bytes"
            | "bytes"
            | "Unit"
            | "Void"
            | "None"
            | "Any"
            | "Unknown"
            | "Elem"
            | "Msg"
            | "Secret"
            | "Public"
            | "Bits"
            | "BitVec"
            | "Word"
            | "u16"
            | "u32"
            | "u64"
            | "u128"
            | "Z"
            | "F"
            | "GF"
            | "List"
            | "Vec"
            | "Array"
            | "Seq"
            | "Set"
            | "Map"
            | "Dict"
            | "Table"
            | "Qubit"
            | "QReg"
            | "Lattice"
            | "Matrix"
            | "Point"
            | "GroupElem"
            | "Circuit"
            | "Share"
            | "Fn"
            | "Scalar"
            | "G"
            | "G1"
            | "G2"
            | "GT"
            | "Field"
            | "Ring"
            | "Poly"
            | "Ciphertext"
            | "Plaintext"
            | "PublicKey"
            | "SecretKey"
            | "Signature"
            | "Commitment"
            | "Proof"
            | "Key"
            | "Nonce"
            | "Tag"
            | "Digest"
            | "Seed"
            | "Note"
            | "Transcript"
    ) {
        return true;
    }
    if let Some(rest) = name.strip_prefix("Z_").or_else(|| name.strip_prefix("F_")) {
        if !rest.is_empty() {
            return true;
        }
    }
    crate::assumptions::lookup_curve_name(name).is_some()
}

fn is_builtin_algebra_name(name: &str) -> bool {
    matches!(
        name,
        "PrimeOrderGroup"
            | "PairingGroup"
            | "BilinearGroup"
            | "RSAGroup"
            | "ClassGroup"
            | "CyclotomicRing"
            | "FiniteField"
            | "GF"
            | "Z"
            | "F"
            | "Lattice"
            | "ModuleLWE"
            | "RingLWE"
            | "Group"
            | "Field"
            | "Ring"
    ) || crate::assumptions::lookup_curve_name(name).is_some()
}

fn check_algebra_bound_known(
    algebra_name: &str,
    full: &str,
    span: Span,
    scope: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let parts: Vec<&str> = full.split('.').collect();
    let last = parts.last().copied().unwrap_or("");
    let first = parts.first().copied().unwrap_or("");
    let known = is_builtin_algebra_name(full)
        || (parts.len() == 1 && (is_builtin_algebra_name(last) || scope.contains(last)))
        || (parts.len() == 2 && first == "Curve" && is_builtin_algebra_name(last))
        || (parts.len() > 1 && first != "Curve" && scope.contains(first))
        || scope.contains(full);
    if !known {
        diags.push(
            DiagnosticEnvelope::error(
                "E_NAME_UNDEFINED",
                OvenVerdict::Raw,
                span,
                format!("algebra '{algebra_name}' references unknown curve or algebra '{full}'"),
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair(format!(
                "Use a catalogued curve/group (e.g. `Ristretto255`, `Curve.P256`, `BLS12-381`) or declare '{full}' in scope."
            )),
        );
    }
}

fn check_type_expr_known(
    ty: &TypeExpr,
    span: Span,
    owner_desc: &str,
    scope: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match ty {
        TypeExpr::Named { path, args } => {
            if let Some(first) = path.first() {
                let full = path.join(".");
                let last = path.last().map(String::as_str).unwrap_or("");
                let known = if path.len() == 1 {
                    is_builtin_type_name(last) || scope.contains(last)
                } else {
                    scope.contains(&full)
                        || scope.contains(first)
                        || is_builtin_type_name(&full)
                        || crate::assumptions::lookup_curve_name(&full).is_some()
                };
                if !known {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_NAME_UNDEFINED",
                            OvenVerdict::Raw,
                            span,
                            format!("{owner_desc} references unknown type '{full}'"),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(format!(
                            "Declare or import type '{full}', or replace it with a built-in type."
                        )),
                    );
                }
            }
            for arg in args {
                match arg {
                    TypeArg::Type(t) => check_type_expr_known(t, span, owner_desc, scope, diags),
                    TypeArg::Named { value, .. } => {
                        if let TypeArg::Type(t) = value.as_ref() {
                            check_type_expr_known(t, span, owner_desc, scope, diags);
                        }
                    }
                    TypeArg::Expr(_) | TypeArg::Star => {}
                }
            }
        }
        TypeExpr::Array { elem, .. } => {
            check_type_expr_known(elem, span, owner_desc, scope, diags);
        }
        TypeExpr::Tuple(xs) => {
            for x in xs {
                check_type_expr_known(x, span, owner_desc, scope, diags);
            }
        }
        TypeExpr::Fn { params, ret } => {
            for p in params {
                check_type_expr_known(p, span, owner_desc, scope, diags);
            }
            check_type_expr_known(ret, span, owner_desc, scope, diags);
        }
        TypeExpr::Circuit { input, output } => {
            check_type_expr_known(input, span, owner_desc, scope, diags);
            check_type_expr_known(output, span, owner_desc, scope, diags);
        }
        TypeExpr::Share { inner, .. } => {
            check_type_expr_known(inner, span, owner_desc, scope, diags);
        }
        TypeExpr::Bits(_) | TypeExpr::Word(_) => {}
    }
}

fn sbox_input_domain_len(ty: &CanonType) -> Option<usize> {
    match ty {
        CanonType::Byte => Some(256),
        CanonType::Bits(Some(w)) | CanonType::Word(Some(w)) if *w <= 16 => {
            Some(1usize << (*w as usize))
        }
        CanonType::ZMod(ModSpec::Const(m)) | CanonType::Field(ModSpec::Const(m))
            if *m > 0 && *m <= 65536 =>
        {
            Some(*m as usize)
        }
        _ => None,
    }
}

fn check_decl_well_formedness(
    level: Level,
    items: &[Spanned<TopDecl>],
    all_decls: &[&Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut scope: BTreeSet<String> = PRELUDE_BUILTINS
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    collect_scope_declared_names(items, &mut scope);
    let aliases = TypeAliasTable::from_decls(all_decls);
    check_decl_well_formedness_in_scope(level, items, &scope, &aliases, diags);
}

fn check_decl_well_formedness_in_scope(
    level: Level,
    items: &[Spanned<TopDecl>],
    scope: &BTreeSet<String>,
    aliases: &TypeAliasTable,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for item in items {
        match &item.node {
            TopDecl::SecParam {
                name,
                default: Some(expr),
            } => {
                let err_msg = match &expr.node {
                    Expr::Int(n) if *n <= 0 => Some(format!(
                        "secparam '{name}' must have a positive integer default value, found {n}"
                    )),
                    Expr::BigInt(raw) => {
                        let trimmed = raw.trim();
                        if trimmed.starts_with('-') || trimmed.bytes().all(|b| b == b'0') {
                            Some(format!(
                                "secparam '{name}' must have a positive integer default value, found {trimmed}"
                            ))
                        } else {
                            None
                        }
                    }
                    Expr::Unary {
                        op: UnaryOp::Neg,
                        expr: inner,
                    } if matches!(inner.node, Expr::Int(_) | Expr::BigInt(_)) => Some(format!(
                        "secparam '{name}' must have a positive integer default value, found negative literal"
                    )),
                    Expr::Str(_)
                    | Expr::Bool(_)
                    | Expr::Float(_)
                    | Expr::List(_)
                    | Expr::Set(_)
                    | Expr::Map(_)
                    | Expr::Tuple(_)
                    | Expr::HexBytes(_)
                    | Expr::Bits { .. } => Some(format!(
                        "secparam '{name}' default value must be a positive integer"
                    )),
                    _ => None,
                };
                if let Some(msg) = err_msg {
                    diags.push(
                        DiagnosticEnvelope::error("E_TYPE_MISMATCH", OvenVerdict::Raw, expr.span, msg)
                            .with_cause(BurnCause::SyntaxOrTypeError)
                            .with_repair(format!(
                                "Set `secparam {name}` to a positive integer such as `128`."
                            )),
                    );
                }
            }
            TopDecl::TypeAlias {
                name,
                params,
                target: Some(ty),
            } if level != Level::L0 => {
                let mut local_scope = scope.clone();
                for p in params {
                    local_scope.insert(p.name.clone());
                }
                check_type_expr_known(
                    ty,
                    item.span,
                    &format!("type alias '{name}'"),
                    &local_scope,
                    diags,
                );
            }
            TopDecl::Algebra {
                name,
                params,
                bounds,
                alias,
                body,
                ..
            } => {
                let mut child_scope = scope.clone();
                for p in params {
                    child_scope.insert(p.name.clone());
                }
                collect_scope_declared_names(body, &mut child_scope);
                if level != Level::L0 {
                    if let Some(TypeExpr::Named { path, .. }) = alias {
                        let full = path.join(".");
                        check_algebra_bound_known(name, &full, item.span, &child_scope, diags);
                    }
                    // Kimi:RT-4-19: validate colon bounds (`algebra G : UnknownCurveXYZ`)
                    // with the same check as `=` aliases instead of ignoring them.
                    for bound in bounds {
                        let head = bound.split(['(', '[']).next().unwrap_or(bound).trim();
                        if !head.is_empty() {
                            check_algebra_bound_known(name, head, item.span, &child_scope, diags);
                        }
                    }
                }
                check_decl_well_formedness_in_scope(level, body, &child_scope, aliases, diags);
            }
            TopDecl::Module { params, body, .. } | TopDecl::Scheme { params, body, .. } => {
                let mut child_scope = scope.clone();
                for p in params {
                    child_scope.insert(p.name.clone());
                }
                collect_scope_declared_names(body, &mut child_scope);
                check_decl_well_formedness_in_scope(level, body, &child_scope, aliases, diags);
            }
            TopDecl::SBox {
                name,
                param,
                table: Some(elems),
                ..
            } => {
                if let Some(ty_expr) = &param.ty {
                    let canon = canonicalize_type(ty_expr, aliases);
                    if let Some(expected_len) = sbox_input_domain_len(&canon) {
                        if elems.len() != expected_len {
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_TYPE_MISMATCH",
                                    OvenVerdict::Raw,
                                    item.span,
                                    format!(
                                        "sbox '{name}' table has {} entries, but input domain `{canon}` requires {expected_len} entries",
                                        elems.len()
                                    ),
                                )
                                .with_cause(BurnCause::SyntaxOrTypeError)
                                .with_repair(format!(
                                    "Provide all {expected_len} entries for domain `{canon}`, or narrow the parameter type."
                                )),
                            );
                        }
                    }
                }
            }
            _ => {}
        }
    }
}
