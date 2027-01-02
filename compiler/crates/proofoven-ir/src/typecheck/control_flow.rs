use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};

#[derive(Default, Clone)]
struct EnumTable {
    by_name: BTreeMap<String, Vec<String>>,
    all_variants: BTreeSet<String>,
}

impl EnumTable {
    fn from_items_with_outer(outer: &EnumTable, items: &[Spanned<TopDecl>]) -> Self {
        let mut table = outer.clone();
        for item in items {
            if let TopDecl::Enum { name, variants, .. } = &item.node {
                let vnames: Vec<String> = variants.iter().map(|(v, _)| v.clone()).collect();
                for v in &vnames {
                    table.all_variants.insert(v.clone());
                }
                table.by_name.insert(name.clone(), vnames);
            }
        }
        collect_qualified_enums(items, "", &mut table);
        table
    }
}

fn collect_qualified_enums(items: &[Spanned<TopDecl>], prefix: &str, table: &mut EnumTable) {
    for item in items {
        if let TopDecl::Module { name, body, .. }
        | TopDecl::Scheme { name, body, .. }
        | TopDecl::Algebra { name, body, .. } = &item.node
        {
            let full = if prefix.is_empty() {
                name.clone()
            } else {
                format!("{prefix}.{name}")
            };
            for sub in body {
                if let TopDecl::Enum {
                    name: ename,
                    variants,
                    ..
                } = &sub.node
                {
                    let vnames: Vec<String> = variants.iter().map(|(v, _)| v.clone()).collect();
                    for v in &vnames {
                        table.all_variants.insert(v.clone());
                    }
                    table.by_name.insert(format!("{full}.{ename}"), vnames);
                }
            }
            collect_qualified_enums(body, &full, table);
        }
    }
}

pub(super) fn check_control_flow_in_decls(
    items: &[Spanned<TopDecl>],
    in_callable: bool,
    loop_depth: usize,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let empty = EnumTable::default();
    check_control_flow_in_decls_with_enums(items, &empty, in_callable, loop_depth, diags);
}

fn check_control_flow_in_decls_with_enums(
    items: &[Spanned<TopDecl>],
    outer_enums: &EnumTable,
    in_callable: bool,
    loop_depth: usize,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let enums = EnumTable::from_items_with_outer(outer_enums, items);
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
                check_control_flow_in_decls_with_enums(body, &enums, false, 0, diags);
            }
            TopDecl::Const { value, .. } | TopDecl::SchemeAlias { value, .. } => {
                check_control_flow_in_expr(&value.node, diags);
            }
            TopDecl::Fn { params, ret, body, .. } => {
                for p in params {
                    if let Some(d) = &p.default {
                        check_control_flow_in_expr(&d.node, diags);
                    }
                }
                check_control_flow_in_stmts(body, true, 0, diags);
                check_fn_returns(item.span, ret.as_ref(), body, &enums, diags);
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
                check_control_flow_in_decls_with_enums(methods, &enums, true, 0, diags);
            }
            TopDecl::Assumption { body, games, .. } => {
                check_control_flow_in_stmts(body, true, 0, diags);
                check_control_flow_in_decls_with_enums(games, &enums, true, 0, diags);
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
        Expr::Slice { base, start, end, .. } => {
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

fn is_unit_ret(ret: &TypeExpr) -> bool {
    match ret {
        TypeExpr::Named { path, args } if args.is_empty() => {
            path.last().is_some_and(|n| n == "Unit" || n == "Void")
        }
        TypeExpr::Tuple(xs) => xs.is_empty(),
        _ => false,
    }
}

fn check_fn_returns(
    fn_span: Span,
    ret: Option<&TypeExpr>,
    body: &[Spanned<Stmt>],
    enums: &EnumTable,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let Some(ret_ty) = ret else {
        return;
    };
    if is_unit_ret(ret_ty) {
        return;
    }
    check_no_bare_return(body, diags);
    if !stmts_definitely_return(body, true, enums) {
        diags.push(
            DiagnosticEnvelope::error(
                "E_TYPE_MISMATCH",
                OvenVerdict::Raw,
                fn_span,
                "function with non-Unit return type does not return a value on all control-flow paths",
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair("Add a `return <expr>` statement (or trailing return expression) on every branch."),
        );
    }
}

fn check_no_bare_return(stmts: &[Spanned<Stmt>], diags: &mut Vec<DiagnosticEnvelope>) {
    for s in stmts {
        match &s.node {
            Stmt::Return(None) => {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        s.span,
                        "bare `return` without value in function with non-Unit return type",
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair("Return an expression matching the declared return type."),
                );
            }
            Stmt::If { then_branch, else_branch, .. } => {
                check_no_bare_return(then_branch, diags);
                if let Some(eb) = else_branch {
                    check_no_bare_return(eb, diags);
                }
            }
            Stmt::Match { arms, .. } => {
                for (_, abody) in arms {
                    check_no_bare_return(abody, diags);
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                check_no_bare_return(body, diags);
            }
            _ => {}
        }
    }
}

fn pattern_is_irrefutable(pat: &Pattern, enums: &EnumTable) -> bool {
    match pat {
        Pattern::Wildcard => true,
        Pattern::Ident(id) => !enums.all_variants.contains(id),
        Pattern::Tuple(elems) => elems.iter().all(|e| pattern_is_irrefutable(e, enums)),
        _ => false,
    }
}

fn match_arms_exhaustive(arms: &[(Pattern, Vec<Spanned<Stmt>>)], enums: &EnumTable) -> bool {
    let mut saw_true = false;
    let mut saw_false = false;
    for (pat, _) in arms {
        if pattern_is_irrefutable(pat, enums) {
            return true;
        }
        if let Pattern::Literal(lit) = pat {
            match lit.node {
                Expr::Bool(true) => saw_true = true,
                Expr::Bool(false) => saw_false = true,
                _ => {}
            }
        }
    }
    if saw_true && saw_false {
        return true;
    }
    for (ename, variants) in &enums.by_name {
        if variants.is_empty() {
            continue;
        }
        let mut covered: BTreeSet<&str> = BTreeSet::new();
        for (pat, _) in arms {
            match pat {
                Pattern::Field { base, field } if base == ename => {
                    if let Some(v) = variants.iter().find(|v| v.as_str() == field.as_str()) {
                        covered.insert(v.as_str());
                    }
                }
                Pattern::Constructor { name, args }
                    if args.iter().all(|a| pattern_is_irrefutable(a, enums)) =>
                {
                    if let Some((base, var)) = name.rsplit_once('.') {
                        if base == ename {
                            if let Some(v) = variants.iter().find(|v| v.as_str() == var) {
                                covered.insert(v.as_str());
                            }
                        }
                    } else if let Some(v) = variants.iter().find(|v| v.as_str() == name.as_str()) {
                        covered.insert(v.as_str());
                    }
                }
                Pattern::Ident(id) => {
                    if let Some(v) = variants.iter().find(|v| v.as_str() == id.as_str()) {
                        covered.insert(v.as_str());
                    }
                }
                _ => {}
            }
        }
        if covered.len() == variants.len() {
            return true;
        }
    }
    false
}

fn stmts_definitely_return(
    stmts: &[Spanned<Stmt>],
    allow_tail_expr: bool,
    enums: &EnumTable,
) -> bool {
    let last_idx = match stmts.len().checked_sub(1) {
        Some(i) => i,
        None => return false,
    };
    for (idx, s) in stmts.iter().enumerate() {
        let is_last = idx == last_idx;
        match &s.node {
            Stmt::Return(Some(_)) | Stmt::Abort(_) => return true,
            Stmt::If { then_branch, else_branch: Some(eb), .. } => {
                let tail = allow_tail_expr && is_last;
                if stmts_definitely_return(then_branch, tail, enums)
                    && stmts_definitely_return(eb, tail, enums)
                {
                    return true;
                }
            }
            Stmt::Match { arms, .. }
                if !arms.is_empty() && match_arms_exhaustive(arms, enums) =>
            {
                let tail = allow_tail_expr && is_last;
                if arms.iter().all(|(_, b)| stmts_definitely_return(b, tail, enums)) {
                    return true;
                }
            }
            Stmt::Loop { body } => {
                let mut saw_bare_break = false;
                let mut saw_value_break = false;
                scan_loop_breaks(body, &mut saw_bare_break, &mut saw_value_break);
                if !saw_bare_break && !saw_value_break {
                    return true;
                }
                if allow_tail_expr && is_last && !saw_bare_break && saw_value_break {
                    return true;
                }
            }
            Stmt::Expr(_) if allow_tail_expr && is_last => return true,
            _ => {}
        }
    }
    false
}

fn scan_loop_breaks(stmts: &[Spanned<Stmt>], saw_bare: &mut bool, saw_val: &mut bool) {
    for s in stmts {
        match &s.node {
            Stmt::Break(None) => *saw_bare = true,
            Stmt::Break(Some(_)) => *saw_val = true,
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                scan_loop_breaks(then_branch, saw_bare, saw_val);
                if let Some(eb) = else_branch {
                    scan_loop_breaks(eb, saw_bare, saw_val);
                }
            }
            Stmt::Match { arms, .. } => {
                for (_, b) in arms {
                    scan_loop_breaks(b, saw_bare, saw_val);
                }
            }
            // Nested loops catch their own breaks.
            Stmt::For { .. } | Stmt::While { .. } | Stmt::Loop { .. } => {}
            _ => {}
        }
    }
}

