use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::attrs::{has_ct_attr, has_secret_attr};
use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::{
    callee_base_name, callee_base_name_of_call, collect_all_top_decls, collect_expr_idents,
    collect_pattern_idents, collect_stmt_idents, collect_stmts_idents, expr_contains_verify_call,
    extract_cohorts, extract_device_hint, format_expr, is_bit_level_type, is_io_expr,
};
use crate::primitives::{scan_legacy_primitives, PrimitiveStatus};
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
            TopDecl::Reduction { body, .. } => {
                check_impure_io_stmts(body, &mut diags);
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
    check_refine_targets_and_thresholds(&all_decls, &mut diags);

    // 13. Cross-party private variable scoping (E_TYPE_CROSS_PARTY_READ)
    //     and explicit recv wire tuple arity checking (E_TYPE_WIRE_ARITY_MISMATCH)
    check_cross_party_and_wire_arity(&all_decls, &mut diags);

    // 14. Sink-based affine freshness for `<-$` nonces (E_TYPE_NONCE_REUSE)
    check_nonce_freshness_decls(&all_decls, &mut diags);

    // 15. Termination `decreases` measure validation (DCL-22, E_LEAN_TERMINATION_UNPROVED)
    check_decreases_measures(ir, &all_decls, &mut diags);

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
        TopDecl::Reduction { params, body, .. } => {
            for p in params {
                if p.ty.as_ref().is_some_and(is_bit_level_type) {
                    env.insert(p.name.clone());
                }
            }
            check_xor_stmts(body, &mut env, diags);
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
            TopDecl::Reduction { assumption, body, .. } => {
                if let Some(a) = assumption {
                    collect_expr_idents(&a.node, &mut roots);
                }
                collect_stmts_idents(body, &mut roots);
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
            let entry = summaries.get_mut(name).unwrap();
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

fn is_proof_ident(name: &str) -> bool {
    let low = name.to_lowercase();
    matches!(low.as_str(), "pi" | "pi_l" | "pi_s" | "proof" | "zkp")
        || low.starts_with("pi_")
        || low.ends_with("_proof")
}

fn collect_proof_vars_in_expr(expr: &Expr, out: &mut Vec<String>) {
    match expr {
        Expr::Ident(s) if is_proof_ident(s) => out.push(s.clone()),
        Expr::Tuple(xs) | Expr::List(xs) => {
            for x in xs {
                collect_proof_vars_in_expr(&x.node, out);
            }
        }
        _ => {}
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

    let mut received_proofs: Vec<(String, Span)> = Vec::new();
    let mut verified_any = false;
    let mut verified_vars: BTreeSet<String> = BTreeSet::new();
    let mut state_updated_before_verify: Option<(String, Span)> = None;
    let mut any_state_updated = false;

    walk_zkp_proto(
        body,
        &state_vars,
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
                    "protocol '{proto_name}' receives proof '{pvar}' and updates state without a dominating verify statement"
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
                    "protocol '{proto_name}' updates state '{svar}' before verifying the received proof"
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
    received_proofs: &mut Vec<(String, Span)>,
    verified_any: &mut bool,
    verified_vars: &mut BTreeSet<String>,
    state_updated_before_verify: &mut Option<(String, Span)>,
    any_state_updated: &mut bool,
) {
    for item in stmts {
        match &item.node {
            ProtoStmt::SendArrow { msg, .. } => {
                let mut pvars = Vec::new();
                collect_proof_vars_in_expr(&msg.node, &mut pvars);
                for v in pvars {
                    if !received_proofs.iter().any(|(existing, _)| existing == &v) {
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
                if is_proof_ident(&n) && !received_proofs.iter().any(|(e, _)| e == &n) {
                    received_proofs.push((n, span));
                }
            }
        }
        Stmt::Verify { cond, .. } => {
            *verified_any = true;
            let mut refs = BTreeSet::new();
            collect_expr_idents(&cond.node, &mut refs);
            for r in refs {
                if is_proof_ident(&r) {
                    verified_vars.insert(r);
                }
            }
        }
        Stmt::Expr(e) if expr_contains_verify_call(&e.node) => {
            *verified_any = true;
            let mut refs = BTreeSet::new();
            collect_expr_idents(&e.node, &mut refs);
            for r in refs {
                if is_proof_ident(&r) {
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
                        is_state_mutation = true;
                        target_name = Some(base.clone());
                    }
                    Pattern::Ident(n) if state_vars.is_empty() && matches!(n.as_str(), "acc" | "state" | "last_round" | "balance" | "ledger") => {
                        is_state_mutation = true;
                        target_name = Some(n.clone());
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

// ---------------------------------------------------------------------------
// 8. E_COHORT_THRESHOLD_EXCEEDS_SIZE / W_COHORT_ZERO_THRESHOLD
// ---------------------------------------------------------------------------

fn check_cohort_declarations(
    decls: &[&Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for decl in decls {
        let (owner_kind, owner_name, body) = match &decl.node {
            TopDecl::Protocol { name, body, .. } => ("protocol", name.as_str(), body.as_slice()),
            TopDecl::Functionality { name, body, .. } => {
                ("functionality", name.as_str(), body.as_slice())
            }
            _ => continue,
        };

        for cohort in extract_cohorts(body) {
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
    walk_an_top_decls(&ir.ast.items, file_allowed, diags);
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
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for item in decls {
        match &item.node {
            TopDecl::Module { attrs, body, .. }
            | TopDecl::Algebra { attrs, body, .. }
            | TopDecl::Scheme { attrs, body, .. }
            | TopDecl::Impl { attrs, body, .. } => {
                let allow = inherited_allow || has_allow_abadi_needham_attr(attrs);
                walk_an_top_decls(body, allow, diags);
            }
            TopDecl::Protocol { attrs, name, params, body, .. } => {
                let allow = inherited_allow || has_allow_abadi_needham_attr(attrs);
                if !allow {
                    lint_protocol_abadi_needham(name, body, diags);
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
                walk_an_top_decls(games, allow, diags);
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

fn is_unauthenticated_sym_enc(callee: &Expr) -> bool {
    let (owner, method) = split_callee_owner_method(callee);
    match (owner, method) {
        (
            Some("AES_CBC" | "AES_CBC_NoMAC" | "AES_CTR" | "AES_CFB" | "AES_OFB"),
            "encrypt" | "enc" | "encrypt_block" | "seal",
        ) => true,
        (Some("AES128" | "AES256" | "ChaCha20"), "encrypt" | "enc") => true,
        (None, "AES_CBC" | "AES_CBC_NoMAC" | "AES_CTR" | "AES_CFB" | "AES_OFB") => true,
        _ => false,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AuthCallKind {
    Encrypt,
    Sign,
}

fn classify_auth_enc_or_sign_call(callee: &Expr) -> Option<AuthCallKind> {
    let (owner, method) = split_callee_owner_method(callee);
    match (owner, method) {
        (
            Some(
                "AES_GCM"
                | "ChaCha20_Poly1305"
                | "ChaCha20Poly1305"
                | "AES_GCM_SIV"
                | "XChaCha20Poly1305"
                | "AEAD"
                | "AES_CBC"
                | "AES_CBC_NoMAC"
                | "AES_CTR"
                | "AES_CFB"
                | "AES_OFB"
                | "AES128"
                | "AES256"
                | "ChaCha20"
                | "RSA_OAEP"
                | "ElGamal"
                | "PKE"
                | "SymEnc"
                | "Enc",
            ),
            "encrypt" | "enc" | "seal",
        ) => Some(AuthCallKind::Encrypt),
        (
            None,
            "Enc"
            | "Encrypt"
            | "SymEnc"
            | "AEAD_Enc"
            | "AES_GCM"
            | "ChaCha20_Poly1305"
            | "ChaCha20Poly1305"
            | "AES_CTR"
            | "AES_CBC"
            | "AES_CBC_NoMAC"
            | "AES_CFB"
            | "AES_OFB",
        ) => Some(AuthCallKind::Encrypt),
        (
            Some("Ed25519" | "MLDSA" | "RSA_PSS" | "ECDSA" | "Schnorr" | "Sig" | "DS" | "Sign"),
            "sign",
        ) => Some(AuthCallKind::Sign),
        (None, "Sign" | "Sig") => Some(AuthCallKind::Sign),
        _ => None,
    }
}

fn is_integrity_primitive_name(name: &str) -> bool {
    matches!(
        name,
        "AES_GCM"
            | "ChaCha20_Poly1305"
            | "ChaCha20Poly1305"
            | "AES_GCM_SIV"
            | "XChaCha20Poly1305"
            | "AEAD"
            | "HMAC_SHA256"
            | "HMAC_SHA512"
            | "HMAC"
            | "AES_CMAC"
            | "CMAC"
            | "Poly1305"
            | "KMAC"
            | "MAC"
            | "Ed25519"
            | "MLDSA"
            | "RSA_PSS"
            | "ECDSA"
            | "Schnorr"
            | "Sign"
            | "Verify"
            | "VerifyExp"
            | "ZKP"
    )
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
                if expr_contains_verify_call(&cond.node) {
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

    fn scan_expr_for_integrity(&mut self, expr: &Expr) {
        match expr {
            Expr::Ident(name) => {
                if is_integrity_primitive_name(name) {
                    self.has_integrity_protection = true;
                }
            }
            Expr::Field { base, field } => {
                if is_integrity_primitive_name(field)
                    || matches!(field.as_str(), "keyed_hash" | "mac" | "tag" | "verify" | "VerifyExp")
                {
                    self.has_integrity_protection = true;
                }
                self.scan_expr_for_integrity(&base.node);
            }
            Expr::Call { callee, using, args } => {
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
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
                for x in xs {
                    self.scan_expr_for_integrity(&x.node);
                }
            }
            Expr::IfExpr { cond, then_expr, else_expr } => {
                self.scan_expr_for_integrity(&cond.node);
                self.scan_expr_for_integrity(&then_expr.node);
                self.scan_expr_for_integrity(&else_expr.node);
            }
            _ => {}
        }
    }
}

fn lint_protocol_abadi_needham(
    proto_name: &str,
    body: &[Spanned<ProtoStmt>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut facts = AnProtoFacts::default();
    facts.collect_proto(body);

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
            if is_unauthenticated_sym_enc(&callee.node) && !facts.has_integrity_protection {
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

            if let Some(kind) = classify_auth_enc_or_sign_call(&callee.node) {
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
                            Expr::Call { callee, .. } if classify_auth_enc_or_sign_call(&callee.node).is_some()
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
            if classify_auth_enc_or_sign_call(&callee.node).is_none() {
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

fn check_refine_targets_and_thresholds(
    decls: &[&Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut known_targets: BTreeSet<String> = BTreeSet::new();
    let mut default_n: Option<i64> = None;

    for decl in decls {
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

    for decl in decls {
        match &decl.node {
            TopDecl::Refine { target, body } => {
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

// ===========================================================================
// 14. Sink-Based Affine Freshness for `<-$` Nonces (E_TYPE_NONCE_REUSE)
// ===========================================================================

#[derive(Debug, Clone)]
struct NonceSampleInfo {
    loop_depth: usize,
    /// Nonce/randomness sink calls that consumed this sampled variable: (span, description).
    sink_uses: Vec<(Span, String)>,
    /// Distinct plaintext expressions masked by this pad via `xor` / `xor_bytes`.
    otp_plaintexts: Vec<(Span, String)>,
    /// Ciphertext variables produced by masking with this pad (so decrypting them is allowed).
    otp_ciphertexts: BTreeSet<String>,
}

#[derive(Debug, Clone, Default)]
struct NonceEnv {
    samples: BTreeMap<String, NonceSampleInfo>,
}

impl NonceEnv {
    fn register_sample(&mut self, var: String, loop_depth: usize) {
        self.samples.insert(
            var,
            NonceSampleInfo {
                loop_depth,
                sink_uses: Vec::new(),
                otp_plaintexts: Vec::new(),
                otp_ciphertexts: BTreeSet::new(),
            },
        );
    }

    fn invalidate(&mut self, var: &str) {
        self.samples.remove(var);
    }

    fn merge_branches(&mut self, a: &NonceEnv, b: &NonceEnv) {
        // Keep the union of recorded uses so a subsequent use after an `if` that already
        // consumed the nonce in either branch is caught, while mutually exclusive branches
        // checked from cloned envs do not conflict with each other.
        for (k, info) in &mut self.samples {
            let mut seen_sinks: BTreeSet<String> =
                info.sink_uses.iter().map(|(_, s)| s.clone()).collect();
            let mut seen_pts: BTreeSet<String> =
                info.otp_plaintexts.iter().map(|(_, s)| s.clone()).collect();
            for br in [a, b] {
                if let Some(bi) = br.samples.get(k) {
                    for (sp, desc) in &bi.sink_uses {
                        if seen_sinks.insert(desc.clone()) {
                            info.sink_uses.push((*sp, desc.clone()));
                        }
                    }
                    for (sp, pt) in &bi.otp_plaintexts {
                        if seen_pts.insert(pt.clone()) {
                            info.otp_plaintexts.push((*sp, pt.clone()));
                        }
                    }
                    info.otp_ciphertexts.extend(bi.otp_ciphertexts.iter().cloned());
                }
            }
        }
    }
}

fn check_nonce_freshness_decls(decls: &[&Spanned<TopDecl>], diags: &mut Vec<DiagnosticEnvelope>) {
    for decl in decls {
        match &decl.node {
            TopDecl::Fn { body, .. }
            | TopDecl::Reduction { body, .. }
            | TopDecl::Simulator { body, .. }
            | TopDecl::Oracle { body, .. } => {
                let mut env = NonceEnv::default();
                check_nonce_stmts(body, 0, &mut env, diags);
            }
            TopDecl::Protocol { body, .. } | TopDecl::Functionality { body, .. } => {
                let mut env = NonceEnv::default();
                check_nonce_proto(body, 0, &mut env, diags);
            }
            TopDecl::Game { patches, body, .. } => {
                let mut env = NonceEnv::default();
                for p in patches {
                    match &p.node {
                        GamePatch::OnHandler { body: hb, .. } => {
                            let mut henv = env.clone();
                            check_nonce_stmts(hb, 0, &mut henv, diags);
                        }
                        GamePatch::Stmt(s) => {
                            let slice = [Spanned::new(s.clone(), p.span)];
                            check_nonce_stmts(&slice, 0, &mut env, diags);
                        }
                        _ => {}
                    }
                }
                check_nonce_stmts(body, 0, &mut env, diags);
            }
            _ => {}
        }
    }
}

fn check_nonce_proto(
    stmts: &[Spanned<ProtoStmt>],
    loop_depth: usize,
    env: &mut NonceEnv,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for item in stmts {
        match &item.node {
            ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                check_nonce_proto(body, loop_depth, env, diags);
            }
            ProtoStmt::LoopRound { body, .. } => {
                check_nonce_proto(body, loop_depth + 1, env, diags);
            }
            ProtoStmt::PartyBlock { body, .. } => {
                check_nonce_stmts(body, loop_depth, env, diags);
            }
            ProtoStmt::OnHandler { body, .. } => {
                let mut henv = env.clone();
                check_nonce_stmts(body, loop_depth, &mut henv, diags);
            }
            ProtoStmt::Stmt(s) => {
                let slice = [Spanned::new(s.clone(), item.span)];
                check_nonce_stmts(&slice, loop_depth, env, diags);
            }
            _ => {}
        }
    }
}

fn check_nonce_stmts(
    stmts: &[Spanned<Stmt>],
    loop_depth: usize,
    env: &mut NonceEnv,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for s in stmts {
        match &s.node {
            Stmt::Sample { pattern, dist } => {
                check_nonce_expr(&dist.node, dist.span, None, loop_depth, env, diags);
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for v in bound {
                    env.register_sample(v, loop_depth);
                }
            }
            Stmt::Assign { pattern, value, .. } => {
                let lhs_ident = match pattern {
                    Pattern::Ident(id) => Some(id.as_str()),
                    _ => None,
                };
                check_nonce_expr(&value.node, value.span, lhs_ident, loop_depth, env, diags);
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                let is_inline_sample = matches!(value.node, Expr::InlineSample(_));
                for v in bound {
                    if is_inline_sample {
                        env.register_sample(v, loop_depth);
                    } else {
                        env.invalidate(&v);
                    }
                }
            }
            Stmt::Recv { pattern, source, .. } => {
                check_nonce_expr(&source.node, source.span, None, loop_depth, env, diags);
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for v in bound {
                    env.invalidate(&v);
                }
            }
            Stmt::Send { msg, .. }
            | Stmt::Deliver { msg, .. }
            | Stmt::Output(msg)
            | Stmt::Yield(msg)
            | Stmt::Expr(msg) => {
                check_nonce_expr(&msg.node, msg.span, None, loop_depth, env, diags);
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                check_nonce_expr(&cond.node, cond.span, None, loop_depth, env, diags);
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                check_nonce_expr(&e.node, e.span, None, loop_depth, env, diags);
            }
            Stmt::If { cond, then_branch, else_branch } => {
                check_nonce_expr(&cond.node, cond.span, None, loop_depth, env, diags);
                let mut then_env = env.clone();
                check_nonce_stmts(then_branch, loop_depth, &mut then_env, diags);
                let mut else_env = env.clone();
                if let Some(eb) = else_branch {
                    check_nonce_stmts(eb, loop_depth, &mut else_env, diags);
                }
                env.merge_branches(&then_env, &else_env);
            }
            Stmt::Match { scrutinee, arms } => {
                check_nonce_expr(&scrutinee.node, scrutinee.span, None, loop_depth, env, diags);
                let mut merged = env.clone();
                for (_, arm_body) in arms {
                    let mut arm_env = env.clone();
                    check_nonce_stmts(arm_body, loop_depth, &mut arm_env, diags);
                    merged.merge_branches(&arm_env, env);
                }
                *env = merged;
            }
            Stmt::For { iter, body, .. } => {
                check_nonce_expr(&iter.node, iter.span, None, loop_depth, env, diags);
                check_nonce_stmts(body, loop_depth + 1, env, diags);
            }
            Stmt::While { cond, body, .. } => {
                check_nonce_expr(&cond.node, cond.span, None, loop_depth, env, diags);
                check_nonce_stmts(body, loop_depth + 1, env, diags);
            }
            Stmt::Loop { body } => {
                check_nonce_stmts(body, loop_depth + 1, env, diags);
            }
            _ => {}
        }
    }
}

fn emit_nonce_reuse(
    var: &str,
    span: Span,
    reason: String,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    diags.push(
        DiagnosticEnvelope::error(
            "E_TYPE_NONCE_REUSE",
            OvenVerdict::Burnt,
            span,
            format!("affine nonce freshness violation on '{var}': {reason}"),
        )
        .with_cause(BurnCause::AttackWitness)
        .with_repair(format!(
            "Sample a fresh independent randomness value via `{var} <-$ ...` inside the loop or before each encryption/signature/masking call."
        )),
    );
}

fn consume_nonce_arg(
    var: &str,
    use_span: Span,
    sink_desc: &str,
    loop_depth: usize,
    env: &mut NonceEnv,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let Some(info) = env.samples.get_mut(var) else {
        return;
    };
    if loop_depth > info.loop_depth {
        emit_nonce_reuse(
            var,
            use_span,
            format!(
                "randomness sampled outside a loop is reused as the nonce/randomness argument in '{sink_desc}' inside the loop"
            ),
            diags,
        );
    } else if let Some((_, prev_sink)) = info.sink_uses.first() {
        emit_nonce_reuse(
            var,
            use_span,
            format!(
                "randomness sampled via `<-$` is reused in '{sink_desc}' (already consumed by '{prev_sink}')"
            ),
            diags,
        );
    }
    info.sink_uses.push((use_span, sink_desc.to_string()));
}

fn consume_otp_mask(
    pad_var: &str,
    other_expr: &Expr,
    lhs_ident: Option<&str>,
    use_span: Span,
    sink_desc: &str,
    loop_depth: usize,
    env: &mut NonceEnv,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let Some(info) = env.samples.get_mut(pad_var) else {
        return;
    };
    // Decrypting a ciphertext previously produced with this pad is NOT two-time-pad reuse.
    if let Expr::Ident(other_id) = other_expr {
        if info.otp_ciphertexts.contains(other_id) {
            return;
        }
    }
    // Single-expression key whitening (e.g. Even-Mansour `P(x xor k) xor k`) references the key
    // inside `other_expr` itself and is NOT encrypting two independent plaintexts with one pad.
    let mut other_idents = BTreeSet::new();
    collect_expr_idents(other_expr, &mut other_idents);
    if other_idents.contains(pad_var) {
        return;
    }
    let other_repr = format_expr(other_expr);
    if loop_depth > info.loop_depth {
        emit_nonce_reuse(
            pad_var,
            use_span,
            format!(
                "one-time pad sampled outside a loop is reused in '{sink_desc}' inside the loop"
            ),
            diags,
        );
    } else if let Some((_, prev_pt)) = info.otp_plaintexts.first() {
        if prev_pt != &other_repr {
            emit_nonce_reuse(
                pad_var,
                use_span,
                format!(
                    "one-time pad sampled via `<-$` masks two distinct values ('{prev_pt}' and '{other_repr}') in '{sink_desc}'"
                ),
                diags,
            );
        }
    }
    info.otp_plaintexts.push((use_span, other_repr));
    if let Some(ct_name) = lhs_ident {
        info.otp_ciphertexts.insert(ct_name.to_string());
    }
}

fn select_nonce_arg_expr<'a>(callee: &Expr, args: &'a [CallArg]) -> Option<(&'a Spanned<Expr>, String)> {
    let (receiver_opt, leaf) = match callee {
        Expr::Field { base, field } => {
            let recv = match &base.node {
                Expr::Ident(id) => Some(id.as_str()),
                Expr::Field { field: f, .. } => Some(f.as_str()),
                _ => None,
            };
            (recv, field.as_str())
        }
        Expr::Ident(name) => (None, name.as_str()),
        _ => return None,
    };

    let leaf_lower = leaf.to_ascii_lowercase();
    let recv_lower = receiver_opt.map(|r| r.to_ascii_lowercase());
    let sink_name = match receiver_opt {
        Some(r) => format!("{r}.{leaf}"),
        None => leaf.to_string(),
    };

    // 1. Encryption / AEAD sinks
    let is_enc = matches!(
        leaf_lower.as_str(),
        "encrypt"
            | "enc"
            | "seal"
            | "aead_enc"
            | "aead_encrypt"
            | "aes_gcm_enc"
            | "aes_ctr_enc"
            | "chacha20_encrypt"
            | "chacha20_poly1305_encrypt"
            | "ascon_encrypt"
            | "salsa20_encrypt"
    );
    if is_enc {
        // Prefer explicitly named nonce/iv/rand parameter.
        for a in args {
            if let Some(name) = &a.name {
                let nl = name.to_ascii_lowercase();
                if matches!(nl.as_str(), "nonce" | "iv" | "n" | "r" | "rand" | "randomness") {
                    return Some((&a.value, sink_name));
                }
            }
        }
        // Skip multi-arg PKE/ABE/Broadcast schemes whose arguments are (pk, policy/set, pt)
        // with internal randomness rather than an explicit caller-supplied nonce.
        let is_no_explicit_nonce = recv_lower.as_deref().is_some_and(|r| {
            r.contains("broadcast")
                || r == "abe"
                || r.contains("traitor")
                || r == "ipfe"
        });
        if is_no_explicit_nonce {
            return None;
        }
        // ProofOven stdlib block-cipher modes take (pt, key, iv) -> arg 2 is IV/nonce!
        let is_pt_key_iv = recv_lower.as_deref().is_some_and(|r| {
            r.contains("aes_ctr")
                || r.contains("aes_cbc")
                || r.contains("aes_cfb")
                || r.contains("aes_ofb")
        });
        if is_pt_key_iv {
            if args.len() >= 3 {
                return Some((&args[2].value, sink_name));
            }
            return None;
        }
        let is_pke = recv_lower.as_deref().is_some_and(|r| {
            r.contains("elgamal")
                || r.contains("paillier")
                || r.contains("rsa")
                || r.contains("pke")
                || r.contains("kyber")
                || r.contains("mlkem")
                || r.contains("lwe")
        });
        if is_pke {
            if args.len() >= 3 {
                return Some((&args[2].value, sink_name));
            }
            return None;
        }
        // Symmetric AEAD / stream encryption: (key, nonce, [aad,] plaintext)
        if args.len() >= 3 {
            return Some((&args[1].value, sink_name));
        }
        return None;
    }

    // 2. Signature / pre-sign sinks
    let is_sign = matches!(
        leaf_lower.as_str(),
        "sign" | "sign_with_nonce" | "ecdsa_sign" | "schnorr_sign" | "dsa_sign" | "pre_sign"
    );
    if is_sign {
        for a in args {
            if let Some(name) = &a.name {
                let nl = name.to_ascii_lowercase();
                if matches!(nl.as_str(), "k" | "nonce" | "r" | "rand" | "randomness") {
                    return Some((&a.value, sink_name));
                }
            }
        }
        if args.len() >= 3 {
            return Some((&args[2].value, sink_name));
        }
        return None;
    }

    // 3. Commitment sinks: commit(msg, r)
    if matches!(leaf_lower.as_str(), "commit" | "pedersen_commit") {
        for a in args {
            if let Some(name) = &a.name {
                let nl = name.to_ascii_lowercase();
                if matches!(nl.as_str(), "r" | "rand" | "blind" | "opening" | "nonce") {
                    return Some((&a.value, sink_name));
                }
            }
        }
        if args.len() >= 2 {
            return Some((&args[1].value, sink_name));
        }
        return None;
    }

    None
}

fn check_nonce_expr(
    expr: &Expr,
    span: Span,
    lhs_ident: Option<&str>,
    loop_depth: usize,
    env: &mut NonceEnv,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match expr {
        Expr::Call { callee, using, args } => {
            // Recurse into sub-expressions first.
            check_nonce_expr(&callee.node, callee.span, None, loop_depth, env, diags);
            for (_, e) in using {
                check_nonce_expr(&e.node, e.span, None, loop_depth, env, diags);
            }
            for a in args {
                check_nonce_expr(&a.value.node, a.value.span, None, loop_depth, env, diags);
            }

            // Check OTP `xor_bytes(a, b)` masking.
            if callee_base_name(&callee.node) == Some("xor_bytes") && args.len() == 2 {
                let a0 = &args[0].value;
                let a1 = &args[1].value;
                if let Expr::Ident(id0) = &a0.node {
                    if env.samples.contains_key(id0) {
                        consume_otp_mask(
                            id0, &a1.node, lhs_ident, span, "xor_bytes", loop_depth, env, diags,
                        );
                    }
                }
                if let Expr::Ident(id1) = &a1.node {
                    if env.samples.contains_key(id1) {
                        consume_otp_mask(
                            id1, &a0.node, lhs_ident, span, "xor_bytes", loop_depth, env, diags,
                        );
                    }
                }
                return;
            }

            // Check encryption / AEAD / signing / commitment nonce argument.
            if let Some((nonce_arg, sink_desc)) = select_nonce_arg_expr(&callee.node, args) {
                if let Expr::Ident(var) = &nonce_arg.node {
                    consume_nonce_arg(var, nonce_arg.span, &sink_desc, loop_depth, env, diags);
                }
            }
        }
        Expr::Binary { op: BinOp::Xor, lhs, rhs } => {
            check_nonce_expr(&lhs.node, lhs.span, None, loop_depth, env, diags);
            check_nonce_expr(&rhs.node, rhs.span, None, loop_depth, env, diags);
            if let Expr::Ident(id0) = &lhs.node {
                if env.samples.contains_key(id0) {
                    consume_otp_mask(id0, &rhs.node, lhs_ident, span, "xor", loop_depth, env, diags);
                }
            }
            if let Expr::Ident(id1) = &rhs.node {
                if env.samples.contains_key(id1) {
                    consume_otp_mask(id1, &lhs.node, lhs_ident, span, "xor", loop_depth, env, diags);
                }
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            check_nonce_expr(&lhs.node, lhs.span, None, loop_depth, env, diags);
            check_nonce_expr(&rhs.node, rhs.span, None, loop_depth, env, diags);
        }
        Expr::Unary { expr: inner, .. }
        | Expr::InlineSample(inner)
        | Expr::Card(inner)
        | Expr::Prob(inner) => {
            check_nonce_expr(&inner.node, inner.span, None, loop_depth, env, diags);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                check_nonce_expr(&x.node, x.span, None, loop_depth, env, diags);
            }
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                check_nonce_expr(&k.node, k.span, None, loop_depth, env, diags);
                check_nonce_expr(&v.node, v.span, None, loop_depth, env, diags);
            }
        }
        Expr::Field { base, .. } => {
            check_nonce_expr(&base.node, base.span, None, loop_depth, env, diags);
        }
        Expr::Index { base, index } => {
            check_nonce_expr(&base.node, base.span, None, loop_depth, env, diags);
            check_nonce_expr(&index.node, index.span, None, loop_depth, env, diags);
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            check_nonce_expr(&cond.node, cond.span, None, loop_depth, env, diags);
            let mut te = env.clone();
            check_nonce_expr(&then_expr.node, then_expr.span, lhs_ident, loop_depth, &mut te, diags);
            let mut ee = env.clone();
            check_nonce_expr(&else_expr.node, else_expr.span, lhs_ident, loop_depth, &mut ee, diags);
            env.merge_branches(&te, &ee);
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// 15. Termination `decreases` Measure Validation (DCL-22)
//     - E_LEAN_TERMINATION_UNPROVED
// ---------------------------------------------------------------------------

struct RecursiveCallSite {
    span: Span,
    resolved_args: Vec<(Option<String>, Expr)>,
}

fn check_decreases_measures(
    ir: &TypedIr,
    decls: &[&Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for decl in decls {
        let TopDecl::Fn {
            name,
            params,
            decreases,
            body,
            ..
        } = &decl.node
        else {
            continue;
        };

        let param_names: Vec<&str> = params.iter().map(|p| p.name.as_str()).collect();
        let param_set: BTreeSet<&str> = param_names.iter().copied().collect();

        let mut local_defs: BTreeMap<String, Expr> = BTreeMap::new();
        let mut calls: Vec<RecursiveCallSite> = Vec::new();
        collect_direct_recursive_calls(name, body, &mut local_defs, &mut calls);

        match decreases {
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
                                "function '{name}' declares `decreases {}` referencing undeclared identifier(s) [{}] (parameters: [{valid_params}])",
                                format_expr(&measure_expr.node),
                                unknown_vars.join(", ")
                            ),
                        )
                        .with_cause(BurnCause::CapabilityGap)
                        .with_repair(format!(
                            "Specify a `decreases` measure using only parameter(s) of '{name}' ({valid_params})."
                        )),
                    );
                    continue;
                }

                // 2. If the function is directly recursive, every recursive call must strictly decrease
                //    the declared measure.
                if !calls.is_empty() {
                    if measure_vars.is_empty() {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_LEAN_TERMINATION_UNPROVED",
                                OvenVerdict::Underbaked,
                                measure_expr.span,
                                format!(
                                    "recursive function '{name}' declares constant `decreases {}` which cannot strictly decrease on recursive calls",
                                    format_expr(&measure_expr.node)
                                ),
                            )
                            .with_cause(BurnCause::CapabilityGap)
                            .with_repair(format!(
                                "Specify a parameter-dependent `decreases` measure for '{name}'."
                            )),
                        );
                        continue;
                    }

                    for call in &calls {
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
                                        "recursive call to '{name}' does not strictly decrease declared measure `decreases {}`",
                                        format_expr(&measure_expr.node)
                                    ),
                                )
                                .with_cause(BurnCause::CapabilityGap)
                                .with_repair(format!(
                                    "Pass a strictly smaller argument for `{}` on every recursive call to '{name}' (e.g. `n - 1`, `n / 2`, `a % b`, or `xs[1..]`).",
                                    format_expr(&measure_expr.node)
                                )),
                            );
                        }
                    }
                }
            }
            None => {
                // At L3, directly recursive functions require an explicit `decreases` measure.
                if ir.level == Level::L3 && !calls.is_empty() {
                    let hint_param = param_names.first().copied().unwrap_or("n");
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_LEAN_TERMINATION_UNPROVED",
                            OvenVerdict::Underbaked,
                            decl.span,
                            format!(
                                "directly recursive function '{name}' lacks a `decreases` termination measure required at level L3"
                            ),
                        )
                        .with_cause(BurnCause::CapabilityGap)
                        .with_repair(format!(
                            "Add a `decreases` measure to '{name}' (e.g. `fn {name}(...) decreases {hint_param}:`) whose measure strictly decreases on every recursive call."
                        )),
                    );
                }
            }
        }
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

fn collect_direct_recursive_calls(
    fn_name: &str,
    stmts: &[Spanned<Stmt>],
    local_defs: &mut BTreeMap<String, Expr>,
    out: &mut Vec<RecursiveCallSite>,
) {
    for stmt in stmts {
        match &stmt.node {
            Stmt::Assign { pattern, value, .. } => {
                collect_direct_recursive_calls_expr(
                    fn_name,
                    &value.node,
                    value.span,
                    local_defs,
                    out,
                );
                let resolved_val = substitute_locals(&value.node, local_defs, 4);
                match pattern {
                    Pattern::Ident(var) => {
                        local_defs.insert(var.clone(), resolved_val);
                    }
                    other => {
                        let mut bound = Vec::new();
                        collect_pattern_idents(other, &mut bound);
                        for b in bound {
                            local_defs.remove(&b);
                        }
                    }
                }
            }
            Stmt::Sample { pattern, dist } => {
                collect_direct_recursive_calls_expr(fn_name, &dist.node, dist.span, local_defs, out);
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for b in bound {
                    local_defs.remove(&b);
                }
            }
            Stmt::Recv { pattern, source, .. } => {
                collect_direct_recursive_calls_expr(
                    fn_name,
                    &source.node,
                    source.span,
                    local_defs,
                    out,
                );
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for b in bound {
                    local_defs.remove(&b);
                }
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                collect_direct_recursive_calls_expr(fn_name, &cond.node, cond.span, local_defs, out);
            }
            Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
                collect_direct_recursive_calls_expr(fn_name, &e.node, e.span, local_defs, out);
            }
            Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
                collect_direct_recursive_calls_expr(fn_name, &msg.node, msg.span, local_defs, out);
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                collect_direct_recursive_calls_expr(fn_name, &e.node, e.span, local_defs, out);
            }
            Stmt::Print(xs) | Stmt::Log(xs) => {
                for x in xs {
                    collect_direct_recursive_calls_expr(fn_name, &x.node, x.span, local_defs, out);
                }
            }
            Stmt::For { var, iter, body } => {
                collect_direct_recursive_calls_expr(fn_name, &iter.node, iter.span, local_defs, out);
                let mut loop_defs = local_defs.clone();
                let mut bound = Vec::new();
                collect_pattern_idents(var, &mut bound);
                for b in bound {
                    loop_defs.remove(&b);
                }
                invalidate_mutated_locals(body, &mut loop_defs);
                collect_direct_recursive_calls(fn_name, body, &mut loop_defs, out);
                invalidate_mutated_locals(body, local_defs);
            }
            Stmt::While { cond, body, .. } => {
                invalidate_mutated_locals(body, local_defs);
                collect_direct_recursive_calls_expr(fn_name, &cond.node, cond.span, local_defs, out);
                let mut loop_defs = local_defs.clone();
                collect_direct_recursive_calls(fn_name, body, &mut loop_defs, out);
                invalidate_mutated_locals(body, local_defs);
            }
            Stmt::Loop { body } => {
                invalidate_mutated_locals(body, local_defs);
                let mut loop_defs = local_defs.clone();
                collect_direct_recursive_calls(fn_name, body, &mut loop_defs, out);
                invalidate_mutated_locals(body, local_defs);
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                collect_direct_recursive_calls_expr(fn_name, &cond.node, cond.span, local_defs, out);
                let mut then_defs = local_defs.clone();
                collect_direct_recursive_calls(fn_name, then_branch, &mut then_defs, out);
                if let Some(eb) = else_branch {
                    let mut else_defs = local_defs.clone();
                    collect_direct_recursive_calls(fn_name, eb, &mut else_defs, out);
                    local_defs.retain(|k, v| {
                        then_defs.get(k) == Some(v) && else_defs.get(k) == Some(v)
                    });
                } else {
                    invalidate_mutated_locals(then_branch, local_defs);
                }
            }
            Stmt::Match { scrutinee, arms } => {
                collect_direct_recursive_calls_expr(
                    fn_name,
                    &scrutinee.node,
                    scrutinee.span,
                    local_defs,
                    out,
                );
                for (pat, arm_body) in arms {
                    let mut arm_defs = local_defs.clone();
                    let mut bound = Vec::new();
                    collect_pattern_idents(pat, &mut bound);
                    for b in bound {
                        arm_defs.remove(&b);
                    }
                    collect_direct_recursive_calls(fn_name, arm_body, &mut arm_defs, out);
                    invalidate_mutated_locals(arm_body, local_defs);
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

fn collect_direct_recursive_calls_expr(
    fn_name: &str,
    expr: &Expr,
    span: Span,
    local_defs: &BTreeMap<String, Expr>,
    out: &mut Vec<RecursiveCallSite>,
) {
    match expr {
        Expr::Call { callee, using, args } => {
            if matches!(&callee.node, Expr::Ident(c) if c == fn_name) {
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
                    span,
                    resolved_args,
                });
            }
            collect_direct_recursive_calls_expr(fn_name, &callee.node, callee.span, local_defs, out);
            for (_, e) in using {
                collect_direct_recursive_calls_expr(fn_name, &e.node, e.span, local_defs, out);
            }
            for a in args {
                collect_direct_recursive_calls_expr(
                    fn_name,
                    &a.value.node,
                    a.value.span,
                    local_defs,
                    out,
                );
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_direct_recursive_calls_expr(fn_name, &lhs.node, lhs.span, local_defs, out);
            collect_direct_recursive_calls_expr(fn_name, &rhs.node, rhs.span, local_defs, out);
        }
        Expr::Unary { expr: inner, .. }
        | Expr::InlineSample(inner)
        | Expr::Card(inner)
        | Expr::Prob(inner) => {
            collect_direct_recursive_calls_expr(fn_name, &inner.node, inner.span, local_defs, out);
        }
        Expr::Field { base, .. } => {
            collect_direct_recursive_calls_expr(fn_name, &base.node, base.span, local_defs, out);
        }
        Expr::Index { base, index } => {
            collect_direct_recursive_calls_expr(fn_name, &base.node, base.span, local_defs, out);
            collect_direct_recursive_calls_expr(fn_name, &index.node, index.span, local_defs, out);
        }
        Expr::Slice { base, start, end } => {
            collect_direct_recursive_calls_expr(fn_name, &base.node, base.span, local_defs, out);
            if let Some(s) = start {
                collect_direct_recursive_calls_expr(fn_name, &s.node, s.span, local_defs, out);
            }
            if let Some(e) = end {
                collect_direct_recursive_calls_expr(fn_name, &e.node, e.span, local_defs, out);
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_direct_recursive_calls_expr(fn_name, &x.node, x.span, local_defs, out);
            }
        }
        Expr::Map(pairs) => {
            for (k, v) in pairs {
                collect_direct_recursive_calls_expr(fn_name, &k.node, k.span, local_defs, out);
                collect_direct_recursive_calls_expr(fn_name, &v.node, v.span, local_defs, out);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_direct_recursive_calls_expr(fn_name, &cond.node, cond.span, local_defs, out);
            collect_direct_recursive_calls_expr(
                fn_name,
                &then_expr.node,
                then_expr.span,
                local_defs,
                out,
            );
            collect_direct_recursive_calls_expr(
                fn_name,
                &else_expr.node,
                else_expr.span,
                local_defs,
                out,
            );
        }
        Expr::Lambda { params, body } => {
            let mut inner_defs = local_defs.clone();
            for p in params {
                inner_defs.remove(&p.name);
            }
            match body {
                LambdaBody::Expr(e) => {
                    collect_direct_recursive_calls_expr(
                        fn_name,
                        &e.node,
                        e.span,
                        &inner_defs,
                        out,
                    );
                }
                LambdaBody::Block(stmts) => {
                    collect_direct_recursive_calls(fn_name, stmts, &mut inner_defs, out);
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
