use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::{
    callee_base_name, callee_base_name_of_call, collect_all_top_decls, collect_expr_idents,
    collect_pattern_idents, collect_stmt_idents, collect_stmts_idents, expr_contains_verify_call,
    extract_cohorts, extract_device_hint, format_expr, has_attr, is_bit_level_type, is_io_expr,
};
use crate::primitives::{scan_legacy_primitives, PrimitiveStatus};
use crate::types::TypedIr;

/// Run static type, purity, constant-time, rigor-level, GPU-offload, and ZKP-verify checks.
pub fn check_types(ir: &TypedIr) -> Vec<DiagnosticEnvelope> {
    let mut diags = Vec::new();
    let all_decls = collect_all_top_decls(&ir.ast.items);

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

fn has_ct_attr(attrs: &[Attr]) -> bool {
    has_attr(attrs, "constant_time")
        || has_attr(attrs, "ct")
        || attrs.iter().any(|a| {
            a.args.iter().any(|arg| {
                matches!(arg.name.as_deref(), Some("constant_time" | "ct"))
                    || matches!(
                        &arg.value.node,
                        Expr::Ident(id) if id == "constant_time" || id == "ct"
                    )
            })
        })
}

fn has_secret_attr(attrs: &[Attr]) -> bool {
    has_attr(attrs, "secret")
        || attrs.iter().any(|a| {
            a.args.iter().any(|arg| {
                arg.name.as_deref() == Some("secret")
                    || matches!(&arg.value.node, Expr::Ident(id) if id == "secret")
            })
        })
}

fn is_secret_type(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { path, args } => {
            let head = path.last().map(|s| s.as_str()).unwrap_or("");
            if head == "Secret" || head.starts_with("Secret<") {
                return true;
            }
            args.iter().any(|a| match a {
                TypeArg::Type(t) => is_secret_type(t),
                _ => false,
            })
        }
        TypeExpr::Array { elem, .. } => is_secret_type(elem),
        TypeExpr::Tuple(xs) => xs.iter().any(is_secret_type),
        TypeExpr::Share { .. } => true,
        _ => false,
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
