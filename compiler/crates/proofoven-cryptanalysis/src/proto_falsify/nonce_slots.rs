use proofoven_ir::scheme_roles::{PrimitiveRole, resolve_call_schema};
use proofoven_ir::schemes::SchemeInfo;
use proofoven_syntax::{Expr, ProtoStmt, Span, Spanned, Stmt};
use std::collections::{BTreeMap, BTreeSet};

use super::ast_helpers::collect_pattern_idents;
use super::driver::CandidateFn;

pub(super) fn is_key_param_name(name: &str) -> bool {
    matches!(
        name.to_ascii_lowercase().as_str(),
        "key" | "k" | "sk" | "ikm" | "k_enc" | "k_mac"
    )
}

fn is_nonce_param_name(name: &str) -> bool {
    matches!(
        name.to_ascii_lowercase().as_str(),
        "nonce" | "iv" | "n" | "salt"
    )
}

/// Derive reusable-key argument indices from declared scheme `@roles` and
/// function parameter names rather than guessing positional slot 0.
pub(super) fn build_key_param_slots(candidates: &[CandidateFn<'_>]) -> BTreeMap<String, Option<usize>> {
    let mut slots: BTreeMap<String, Option<usize>> = BTreeMap::new();
    let mut bare_conflicts: BTreeSet<String> = BTreeSet::new();
    for cand in candidates {
        let key_idx = cand
            .scheme
            .as_ref()
            .and_then(|sc| sc.roles_key.as_deref())
            .and_then(|rk| cand.params.iter().position(|p| p.name == rk))
            .or_else(|| {
                cand.params
                    .iter()
                    .position(|p| is_key_param_name(&p.name) && !is_nonce_param_name(&p.name))
            });
        let qual_lc = cand.dispatch_name.to_ascii_lowercase();
        slots.insert(qual_lc, key_idx);
        let bare_lc = cand.name.to_ascii_lowercase();
        if let Some(existing) = slots.get(&bare_lc) {
            if *existing != key_idx {
                bare_conflicts.insert(bare_lc);
            }
        } else {
            slots.insert(bare_lc, key_idx);
        }
    }
    for name in bare_conflicts {
        slots.remove(&name);
    }
    slots
}

pub(super) fn loop_var_only_in_reusable_key_slots(
    var_name: &str,
    stmts: &[Spanned<Stmt>],
    key_param_slots: &BTreeMap<String, Option<usize>>,
    schemes: &BTreeMap<String, SchemeInfo>,
) -> bool {
    let mut usage = LoopVarUsage::default();
    for s in stmts {
        classify_var_usage_in_stmt(var_name, &s.node, key_param_slots, schemes, &mut usage);
    }
    usage.used_in_reusable_key_slot && !usage.used_in_other_slot
}

pub(super) fn proto_loop_var_only_in_reusable_key_slots(
    var_name: &str,
    stmts: &[Spanned<ProtoStmt>],
    key_param_slots: &BTreeMap<String, Option<usize>>,
    schemes: &BTreeMap<String, SchemeInfo>,
) -> bool {
    let mut usage = LoopVarUsage::default();
    for s in stmts {
        classify_var_usage_in_proto_stmt(var_name, &s.node, key_param_slots, schemes, &mut usage);
    }
    usage.used_in_reusable_key_slot && !usage.used_in_other_slot
}

#[derive(Default)]
struct LoopVarUsage {
    used_in_reusable_key_slot: bool,
    used_in_other_slot: bool,
}

fn call_callee_path(expr: &Expr) -> String {
    match expr {
        Expr::Ident(s) => s.clone(),
        Expr::Field { base, field } => {
            let prefix = call_callee_path(&base.node);
            if prefix.is_empty() {
                field.clone()
            } else {
                format!("{prefix}.{field}")
            }
        }
        _ => String::new(),
    }
}

fn lookup_key_param_slot(
    key_param_slots: &BTreeMap<String, Option<usize>>,
    callee_lc: &str,
) -> Option<usize> {
    if let Some(schema_slot) = key_param_slots.get(callee_lc) {
        *schema_slot
    } else if let Some(bare) = callee_lc.rsplit('.').next()
        && let Some(schema_slot) = key_param_slots.get(bare)
    {
        *schema_slot
    } else {
        None
    }
}

/// Resolve `(is_non_reusable_otp, reusable_key_arg_index)` using declared
/// `SchemeInfo` metadata first and the exact stdlib role registry second.
/// Undeclared user identifiers never receive a guessed reusable key slot.
pub(super) fn resolve_reusable_key_slot(
    callee_path: &str,
    arg_count: usize,
    schemes: &BTreeMap<String, SchemeInfo>,
    key_param_slots: &BTreeMap<String, Option<usize>>,
) -> (bool, Option<usize>) {
    let schema = resolve_call_schema(callee_path, arg_count, schemes);
    if schema.role == PrimitiveRole::Otp {
        return (true, None);
    }
    let callee_lc = callee_path.to_ascii_lowercase();
    let key_idx = if matches!(schema.role, PrimitiveRole::Aead | PrimitiveRole::SymEnc) {
        // Nonceless AEAD/SymEnc never has a safely reusable key slot in a loop.
        if schema.is_nonce_taking {
            schema
                .key_idx
                .or_else(|| lookup_key_param_slot(key_param_slots, &callee_lc))
        } else {
            None
        }
    } else if schema.role != PrimitiveRole::Unknown {
        if schema.is_reusable_key {
            schema
                .key_idx
                .or_else(|| lookup_key_param_slot(key_param_slots, &callee_lc))
        } else {
            None
        }
    } else {
        lookup_key_param_slot(key_param_slots, &callee_lc)
    };
    (false, key_idx)
}

fn classify_var_usage_in_proto_stmt(
    var_name: &str,
    stmt: &ProtoStmt,
    key_param_slots: &BTreeMap<String, Option<usize>>,
    schemes: &BTreeMap<String, SchemeInfo>,
    usage: &mut LoopVarUsage,
) {
    match stmt {
        ProtoStmt::ManualRound { body, .. }
        | ProtoStmt::LoopRound { body, .. }
        | ProtoStmt::Phase { body, .. } => {
            for s in body {
                classify_var_usage_in_proto_stmt(
                    var_name,
                    &s.node,
                    key_param_slots,
                    schemes,
                    usage,
                );
            }
        }
        ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
            for s in body {
                classify_var_usage_in_stmt(var_name, &s.node, key_param_slots, schemes, usage);
            }
        }
        ProtoStmt::SendArrow { msg, .. } => {
            classify_var_usage_in_expr(var_name, &msg.node, key_param_slots, schemes, usage);
        }
        ProtoStmt::Stmt(s) => {
            classify_var_usage_in_stmt(var_name, s, key_param_slots, schemes, usage);
        }
        ProtoStmt::State(binds) => {
            for (_, e) in binds {
                classify_var_usage_in_expr(var_name, &e.node, key_param_slots, schemes, usage);
            }
        }
    }
}

fn classify_var_usage_in_stmt(
    var_name: &str,
    stmt: &Stmt,
    key_param_slots: &BTreeMap<String, Option<usize>>,
    schemes: &BTreeMap<String, SchemeInfo>,
    usage: &mut LoopVarUsage,
) {
    match stmt {
        Stmt::Assign { pattern, value, .. } => {
            let mut ps = Vec::new();
            collect_pattern_idents(pattern, &mut ps);
            if ps.iter().any(|p| p == var_name) {
                usage.used_in_other_slot = true;
            }
            classify_var_usage_in_expr(var_name, &value.node, key_param_slots, schemes, usage);
        }
        Stmt::Sample { pattern, dist, .. } => {
            let mut ps = Vec::new();
            collect_pattern_idents(pattern, &mut ps);
            if ps.iter().any(|p| p == var_name) {
                usage.used_in_other_slot = true;
            }
            classify_var_usage_in_expr(var_name, &dist.node, key_param_slots, schemes, usage);
        }
        Stmt::Recv {
            pattern, source, ..
        } => {
            let mut ps = Vec::new();
            collect_pattern_idents(pattern, &mut ps);
            if ps.iter().any(|p| p == var_name) {
                usage.used_in_other_slot = true;
            }
            classify_var_usage_in_expr(var_name, &source.node, key_param_slots, schemes, usage);
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            classify_var_usage_in_expr(var_name, &cond.node, key_param_slots, schemes, usage);
        }
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
            classify_var_usage_in_expr(var_name, &e.node, key_param_slots, schemes, usage);
        }
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            classify_var_usage_in_expr(var_name, &msg.node, key_param_slots, schemes, usage);
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
            classify_var_usage_in_expr(var_name, &e.node, key_param_slots, schemes, usage);
        }
        Stmt::Leak(args) => {
            for a in args {
                classify_var_usage_in_expr(
                    var_name,
                    &a.value.node,
                    key_param_slots,
                    schemes,
                    usage,
                );
            }
        }
        Stmt::For { var, iter, body } => {
            let mut ps = Vec::new();
            collect_pattern_idents(var, &mut ps);
            if ps.iter().any(|p| p == var_name) {
                usage.used_in_other_slot = true;
            }
            classify_var_usage_in_expr(var_name, &iter.node, key_param_slots, schemes, usage);
            for s in body {
                classify_var_usage_in_stmt(var_name, &s.node, key_param_slots, schemes, usage);
            }
        }
        Stmt::While {
            cond,
            expected_iters,
            body,
        } => {
            classify_var_usage_in_expr(var_name, &cond.node, key_param_slots, schemes, usage);
            if let Some(ei) = expected_iters {
                classify_var_usage_in_expr(var_name, &ei.node, key_param_slots, schemes, usage);
            }
            for s in body {
                classify_var_usage_in_stmt(var_name, &s.node, key_param_slots, schemes, usage);
            }
        }
        Stmt::Loop { body } => {
            for s in body {
                classify_var_usage_in_stmt(var_name, &s.node, key_param_slots, schemes, usage);
            }
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            classify_var_usage_in_expr(var_name, &cond.node, key_param_slots, schemes, usage);
            for s in then_branch {
                classify_var_usage_in_stmt(var_name, &s.node, key_param_slots, schemes, usage);
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    classify_var_usage_in_stmt(var_name, &s.node, key_param_slots, schemes, usage);
                }
            }
        }
        Stmt::Match { scrutinee, arms } => {
            classify_var_usage_in_expr(var_name, &scrutinee.node, key_param_slots, schemes, usage);
            for (_, body) in arms {
                for s in body {
                    classify_var_usage_in_stmt(var_name, &s.node, key_param_slots, schemes, usage);
                }
            }
        }
        _ => {}
    }
}

fn classify_var_usage_in_expr(
    var_name: &str,
    expr: &Expr,
    key_param_slots: &BTreeMap<String, Option<usize>>,
    schemes: &BTreeMap<String, SchemeInfo>,
    usage: &mut LoopVarUsage,
) {
    match expr {
        Expr::Ident(id) => {
            if id == var_name {
                usage.used_in_other_slot = true;
            }
        }
        Expr::Call {
            callee,
            using,
            args,
        } => {
            classify_var_usage_in_expr(var_name, &callee.node, key_param_slots, schemes, usage);
            for (_, e) in using {
                classify_var_usage_in_expr(var_name, &e.node, key_param_slots, schemes, usage);
            }
            let callee_path = call_callee_path(&callee.node);
            let (is_non_reusable_otp, key_idx) =
                resolve_reusable_key_slot(&callee_path, args.len(), schemes, key_param_slots);
            let has_any_named_key = key_idx.is_some()
                && args
                    .iter()
                    .any(|a| a.name.as_deref().is_some_and(is_key_param_name));
            for (idx, a) in args.iter().enumerate() {
                let is_named_key = a.name.as_deref().is_some_and(is_key_param_name);
                let is_named_nonce = a.name.as_deref().is_some_and(is_nonce_param_name);
                let is_key_slot = if is_non_reusable_otp || is_named_nonce {
                    false
                } else if has_any_named_key {
                    is_named_key
                } else {
                    key_idx == Some(idx)
                };
                if is_key_slot {
                    if let Expr::Ident(id) = &a.value.node {
                        if id == var_name {
                            usage.used_in_reusable_key_slot = true;
                            continue;
                        }
                    }
                }
                classify_var_usage_in_expr(
                    var_name,
                    &a.value.node,
                    key_param_slots,
                    schemes,
                    usage,
                );
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            classify_var_usage_in_expr(var_name, &lhs.node, key_param_slots, schemes, usage);
            classify_var_usage_in_expr(var_name, &rhs.node, key_param_slots, schemes, usage);
        }
        Expr::Unary { expr, .. } | Expr::InlineSample(expr) | Expr::Card(expr) | Expr::Prob(expr) => {
            classify_var_usage_in_expr(var_name, &expr.node, key_param_slots, schemes, usage);
        }
        Expr::Field { base, .. } => {
            classify_var_usage_in_expr(var_name, &base.node, key_param_slots, schemes, usage);
        }
        Expr::Index { base, index } => {
            classify_var_usage_in_expr(var_name, &base.node, key_param_slots, schemes, usage);
            classify_var_usage_in_expr(var_name, &index.node, key_param_slots, schemes, usage);
        }
        Expr::Slice {
            base, start, end, ..
        } => {
            classify_var_usage_in_expr(var_name, &base.node, key_param_slots, schemes, usage);
            if let Some(s) = start {
                classify_var_usage_in_expr(var_name, &s.node, key_param_slots, schemes, usage);
            }
            if let Some(e) = end {
                classify_var_usage_in_expr(var_name, &e.node, key_param_slots, schemes, usage);
            }
        }
        Expr::Range { start, end, .. } => {
            classify_var_usage_in_expr(var_name, &start.node, key_param_slots, schemes, usage);
            classify_var_usage_in_expr(var_name, &end.node, key_param_slots, schemes, usage);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                classify_var_usage_in_expr(var_name, &x.node, key_param_slots, schemes, usage);
            }
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                classify_var_usage_in_expr(var_name, &k.node, key_param_slots, schemes, usage);
                classify_var_usage_in_expr(var_name, &v.node, key_param_slots, schemes, usage);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            classify_var_usage_in_expr(var_name, &cond.node, key_param_slots, schemes, usage);
            classify_var_usage_in_expr(var_name, &then_expr.node, key_param_slots, schemes, usage);
            classify_var_usage_in_expr(var_name, &else_expr.node, key_param_slots, schemes, usage);
        }
        Expr::ListComp {
            elem, iter, filter, ..
        }
        | Expr::SetComp {
            elem, iter, filter, ..
        } => {
            classify_var_usage_in_expr(var_name, &elem.node, key_param_slots, schemes, usage);
            classify_var_usage_in_expr(var_name, &iter.node, key_param_slots, schemes, usage);
            if let Some(f) = filter {
                classify_var_usage_in_expr(var_name, &f.node, key_param_slots, schemes, usage);
            }
        }
        Expr::Lambda { body, .. } => match body {
            proofoven_syntax::LambdaBody::Expr(e) => {
                classify_var_usage_in_expr(var_name, &e.node, key_param_slots, schemes, usage);
            }
            proofoven_syntax::LambdaBody::Block(stmts) => {
                for s in stmts {
                    classify_var_usage_in_stmt(var_name, &s.node, key_param_slots, schemes, usage);
                }
            }
        },
        _ => {}
    }
}

pub(super) fn record_any_sampled_value(
    stmt: &Stmt,
    span: Span,
    out: &mut BTreeMap<String, Span>,
) {
    match stmt {
        Stmt::Sample { pattern, .. } => {
            let mut names = Vec::new();
            collect_pattern_idents(pattern, &mut names);
            for n in names {
                out.insert(n, span);
            }
        }
        Stmt::Assign { pattern, value, .. }
            if matches!(value.node, Expr::InlineSample(_)) =>
        {
            let mut names = Vec::new();
            collect_pattern_idents(pattern, &mut names);
            for n in names {
                out.insert(n, span);
            }
        }
        _ => {}
    }
}

