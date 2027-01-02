use proofoven_syntax::{Expr, LambdaBody, Pattern, Spanned, Stmt, TopDecl};
use std::collections::{BTreeMap, BTreeSet};

use super::assumptions::collect_syntax_stmts_all_idents;
use super::lower_patterns::{expr_flat_name, is_simple_path_expr};

/// Collect all user-defined `fn` names whose bodies perform sampling (`<-$`), oracle/adversary
/// receives (`<-`), inline sampling, or transitively call another impure function (`AUD-PRV-21`).
///
/// RT3-1-4: Stores ALL bodies for every homonymous function across modules, schemes, algebras,
/// and `impl` blocks (both unqualified and module-qualified names) and propagates impurity
/// conservatively across the union so a pure `fn f` in one module can NEVER mask an impure
/// `fn f` in another module.
pub(super) fn is_pure_method_namespace(ns: &str) -> bool {
    matches!(
        ns,
        "math" | "Bytes" | "Bits" | "Utf8" | "Int" | "ZMod" | "Curve"
    )
}

pub fn collect_impure_fns(decls: &[&Spanned<TopDecl>]) -> BTreeSet<String> {
    let mut fn_entries: BTreeMap<String, Vec<(BTreeSet<String>, &[Spanned<Stmt>])>> =
        BTreeMap::new();
    fn gather<'a>(
        decls: &[&'a Spanned<TopDecl>],
        prefix: Option<&str>,
        out: &mut BTreeMap<String, Vec<(BTreeSet<String>, &'a [Spanned<Stmt>])>>,
    ) {
        for d in decls {
            match &d.node {
                TopDecl::Fn {
                    name, params, body, ..
                } => {
                    let pset: BTreeSet<String> = params.iter().map(|p| p.name.clone()).collect();
                    out.entry(name.clone())
                        .or_default()
                        .push((pset.clone(), body.as_slice()));
                    if let Some(p) = prefix {
                        out.entry(format!("{p}.{name}"))
                            .or_default()
                            .push((pset, body.as_slice()));
                    }
                }
                TopDecl::Module { name, body, .. } | TopDecl::Scheme { name, body, .. } => {
                    let next_prefix = match prefix {
                        Some(p) => format!("{p}.{name}"),
                        None => name.clone(),
                    };
                    let refs: Vec<&'a Spanned<TopDecl>> = body.iter().collect();
                    gather(&refs, Some(&next_prefix), out);
                }
                TopDecl::Impl { body, .. } | TopDecl::Algebra { body, .. } => {
                    let refs: Vec<&'a Spanned<TopDecl>> = body.iter().collect();
                    gather(&refs, prefix, out);
                }
                _ => {}
            }
        }
    }
    gather(decls, None, &mut fn_entries);

    // Exhaustive over `Expr` (`DS:EXT-GW5-104`, `DS:EXT-GW5-129`, `DS:EXT-GW5-195`):
    // - Dotted method calls outside known pure namespaces are IMPURE.
    // - Calls with `using` overrides are IMPURE.
    // - Calls to function parameters or arbitrary dynamic callees are IMPURE.
    // - Lambda bodies are recursively inspected with their own params treated as dynamic.
    fn expr_is_directly_impure(e: &Expr, dyn_params: &BTreeSet<String>) -> bool {
        match e {
            Expr::Int(_)
            | Expr::BigInt(_)
            | Expr::Float(_)
            | Expr::Bool(_)
            | Expr::Str(_)
            | Expr::Bits { .. }
            | Expr::HexBytes(_)
            | Expr::Ident(_) => false,
            Expr::InlineSample(_) => true,
            Expr::Unary { expr, .. } | Expr::Card(expr) => {
                expr_is_directly_impure(&expr.node, dyn_params)
            }
            Expr::Prob(_) | Expr::Realizes { .. } | Expr::Indiff { .. } => true,
            Expr::Binary { lhs, rhs, .. } => {
                expr_is_directly_impure(&lhs.node, dyn_params)
                    || expr_is_directly_impure(&rhs.node, dyn_params)
            }
            Expr::Call {
                callee,
                using,
                args,
            } => {
                if !using.is_empty() {
                    return true;
                }
                let callee_impure = match &callee.node {
                    Expr::Ident(id) => dyn_params.contains(id),
                    Expr::Field { base, .. } => {
                        let flat = expr_flat_name(&base.node);
                        !(is_simple_path_expr(&base.node)
                            && !dyn_params.contains(&flat)
                            && is_pure_method_namespace(&flat))
                    }
                    Expr::Lambda { params, body } => {
                        let mut inner = dyn_params.clone();
                        for p in params {
                            inner.insert(p.name.clone());
                        }
                        match body {
                            LambdaBody::Expr(ex) => expr_is_directly_impure(&ex.node, &inner),
                            LambdaBody::Block(stmts) => stmts_are_directly_impure(stmts, &inner),
                        }
                    }
                    _ => true,
                };
                callee_impure
                    || args
                        .iter()
                        .any(|a| expr_is_directly_impure(&a.value.node, dyn_params))
            }
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
                xs.iter().any(|x| expr_is_directly_impure(&x.node, dyn_params))
            }
            Expr::Map(entries) => entries.iter().any(|(k, v)| {
                expr_is_directly_impure(&k.node, dyn_params)
                    || expr_is_directly_impure(&v.node, dyn_params)
            }),
            Expr::ListComp {
                elem, iter, filter, ..
            }
            | Expr::SetComp {
                elem, iter, filter, ..
            } => {
                expr_is_directly_impure(&elem.node, dyn_params)
                    || expr_is_directly_impure(&iter.node, dyn_params)
                    || filter
                        .as_ref()
                        .is_some_and(|f| expr_is_directly_impure(&f.node, dyn_params))
            }
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                expr_is_directly_impure(&cond.node, dyn_params)
                    || expr_is_directly_impure(&then_expr.node, dyn_params)
                    || expr_is_directly_impure(&else_expr.node, dyn_params)
            }
            Expr::Field { base, .. } => expr_is_directly_impure(&base.node, dyn_params),
            Expr::Index { base, index } => {
                expr_is_directly_impure(&base.node, dyn_params)
                    || expr_is_directly_impure(&index.node, dyn_params)
            }
            Expr::Slice { base, start, end, .. } => {
                expr_is_directly_impure(&base.node, dyn_params)
                    || start
                        .as_ref()
                        .is_some_and(|s| expr_is_directly_impure(&s.node, dyn_params))
                    || end
                        .as_ref()
                        .is_some_and(|en| expr_is_directly_impure(&en.node, dyn_params))
            }
            Expr::Range { start, end, .. } => {
                expr_is_directly_impure(&start.node, dyn_params)
                    || expr_is_directly_impure(&end.node, dyn_params)
            }
            Expr::Lambda { params, body } => {
                let mut inner = dyn_params.clone();
                for p in params {
                    inner.insert(p.name.clone());
                }
                match body {
                    LambdaBody::Expr(ex) => expr_is_directly_impure(&ex.node, &inner),
                    LambdaBody::Block(stmts) => stmts_are_directly_impure(stmts, &inner),
                }
            }
        }
    }

    // Exhaustive over `Stmt` (`DS:EXT-GW5-97`): `Assert`, `Verify`, `Sample`, `Recv`, `Leak`,
    // `Abort`, `Send`, `Deliver`, `Print`, `Log`, `Break`, `Continue`, and `StepRound` are ALL
    // observable effects and mark the enclosing helper IMPURE!
    fn stmts_are_directly_impure(stmts: &[Spanned<Stmt>], dyn_params: &BTreeSet<String>) -> bool {
        for s in stmts {
            match &s.node {
                Stmt::Sample { .. }
                | Stmt::Recv { .. }
                | Stmt::Leak(_)
                | Stmt::Abort(_)
                | Stmt::Verify { .. }
                | Stmt::Assert { .. }
                | Stmt::Send { .. }
                | Stmt::Deliver { .. }
                | Stmt::Print(_)
                | Stmt::Log(_)
                | Stmt::Break(_)
                | Stmt::Continue
                | Stmt::StepRound { .. } => {
                    return true;
                }
                Stmt::Assign { pattern, value, .. } => {
                    if matches!(pattern, Pattern::Index { .. } | Pattern::Field { .. } | Pattern::Place { .. })
                        || expr_is_directly_impure(&value.node, dyn_params)
                    {
                        return true;
                    }
                }
                Stmt::Output(value) | Stmt::Yield(value) | Stmt::Expr(value) => {
                    if expr_is_directly_impure(&value.node, dyn_params) {
                        return true;
                    }
                }
                Stmt::Return(Some(e)) => {
                    if expr_is_directly_impure(&e.node, dyn_params) {
                        return true;
                    }
                }
                Stmt::Return(None) => {}
                Stmt::If {
                    cond,
                    then_branch,
                    else_branch,
                } => {
                    if expr_is_directly_impure(&cond.node, dyn_params)
                        || stmts_are_directly_impure(then_branch, dyn_params)
                        || else_branch
                            .as_deref()
                            .is_some_and(|eb| stmts_are_directly_impure(eb, dyn_params))
                    {
                        return true;
                    }
                }
                Stmt::For { iter, body, .. } => {
                    if expr_is_directly_impure(&iter.node, dyn_params)
                        || stmts_are_directly_impure(body, dyn_params)
                    {
                        return true;
                    }
                }
                Stmt::While {
                    cond,
                    expected_iters,
                    body,
                } => {
                    if expr_is_directly_impure(&cond.node, dyn_params)
                        || expected_iters
                            .as_ref()
                            .is_some_and(|e| expr_is_directly_impure(&e.node, dyn_params))
                        || stmts_are_directly_impure(body, dyn_params)
                    {
                        return true;
                    }
                }
                Stmt::Loop { body } => {
                    if stmts_are_directly_impure(body, dyn_params) {
                        return true;
                    }
                }
                Stmt::Match { scrutinee, arms } => {
                    if expr_is_directly_impure(&scrutinee.node, dyn_params)
                        || arms
                            .iter()
                            .any(|(_, b)| stmts_are_directly_impure(b, dyn_params))
                    {
                        return true;
                    }
                }
                Stmt::Time { expr, iters, .. } => {
                    if expr_is_directly_impure(&expr.node, dyn_params)
                        || iters
                            .as_ref()
                            .is_some_and(|i| expr_is_directly_impure(&i.node, dyn_params))
                    {
                        return true;
                    }
                }
                Stmt::BigO { target, vary } => {
                    if expr_is_directly_impure(&target.node, dyn_params)
                        || vary
                            .iter()
                            .any(|(_, e)| expr_is_directly_impure(&e.node, dyn_params))
                    {
                        return true;
                    }
                }
                Stmt::Plot { args } => {
                    if args
                        .iter()
                        .any(|a| expr_is_directly_impure(&a.value.node, dyn_params))
                    {
                        return true;
                    }
                }
            }
        }
        false
    }

    fn collect_dotted_callees_expr(e: &Expr, out: &mut BTreeSet<String>) {
        match e {
            Expr::Call {
                callee,
                using,
                args,
            } => {
                if let Expr::Field { base, field } = &callee.node {
                    out.insert(field.clone());
                    if is_simple_path_expr(&base.node) {
                        out.insert(format!("{}.{field}", expr_flat_name(&base.node)));
                    }
                }
                collect_dotted_callees_expr(&callee.node, out);
                for (_, v) in using {
                    collect_dotted_callees_expr(&v.node, out);
                }
                for a in args {
                    collect_dotted_callees_expr(&a.value.node, out);
                }
            }
            Expr::Unary { expr, .. }
            | Expr::InlineSample(expr)
            | Expr::Card(expr)
            | Expr::Prob(expr) => collect_dotted_callees_expr(&expr.node, out),
            Expr::Binary { lhs, rhs, .. } => {
                collect_dotted_callees_expr(&lhs.node, out);
                collect_dotted_callees_expr(&rhs.node, out);
            }
            Expr::Field { base, .. } => collect_dotted_callees_expr(&base.node, out),
            Expr::Index { base, index } => {
                collect_dotted_callees_expr(&base.node, out);
                collect_dotted_callees_expr(&index.node, out);
            }
            Expr::Slice { base, start, end, .. } => {
                collect_dotted_callees_expr(&base.node, out);
                if let Some(s) = start {
                    collect_dotted_callees_expr(&s.node, out);
                }
                if let Some(en) = end {
                    collect_dotted_callees_expr(&en.node, out);
                }
            }
            Expr::Range { start, end, .. } => {
                collect_dotted_callees_expr(&start.node, out);
                collect_dotted_callees_expr(&end.node, out);
            }
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
                for x in xs {
                    collect_dotted_callees_expr(&x.node, out);
                }
            }
            Expr::Map(entries) => {
                for (k, v) in entries {
                    collect_dotted_callees_expr(&k.node, out);
                    collect_dotted_callees_expr(&v.node, out);
                }
            }
            Expr::ListComp {
                elem, iter, filter, ..
            }
            | Expr::SetComp {
                elem, iter, filter, ..
            } => {
                collect_dotted_callees_expr(&elem.node, out);
                collect_dotted_callees_expr(&iter.node, out);
                if let Some(f) = filter {
                    collect_dotted_callees_expr(&f.node, out);
                }
            }
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                collect_dotted_callees_expr(&cond.node, out);
                collect_dotted_callees_expr(&then_expr.node, out);
                collect_dotted_callees_expr(&else_expr.node, out);
            }
            Expr::Lambda { body, .. } => match body {
                LambdaBody::Expr(ex) => collect_dotted_callees_expr(&ex.node, out),
                LambdaBody::Block(stmts) => collect_dotted_callees_stmts(stmts, out),
            },
            Expr::Realizes { proto, func } => {
                collect_dotted_callees_expr(&proto.node, out);
                collect_dotted_callees_expr(&func.node, out);
            }
            Expr::Indiff {
                construction,
                ideal,
                simulator,
            } => {
                collect_dotted_callees_expr(&construction.node, out);
                collect_dotted_callees_expr(&ideal.node, out);
                if let Some(sim) = simulator {
                    collect_dotted_callees_expr(&sim.node, out);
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

    fn collect_dotted_callees_stmts(stmts: &[Spanned<Stmt>], out: &mut BTreeSet<String>) {
        for s in stmts {
            match &s.node {
                Stmt::Assign { value, .. }
                | Stmt::Output(value)
                | Stmt::Yield(value)
                | Stmt::Expr(value)
                | Stmt::Verify { cond: value, .. }
                | Stmt::Assert { cond: value, .. }
                | Stmt::Send { msg: value, .. }
                | Stmt::Deliver { msg: value, .. } => {
                    collect_dotted_callees_expr(&value.node, out);
                }
                Stmt::Sample { dist, .. } => collect_dotted_callees_expr(&dist.node, out),
                Stmt::Recv { source, .. } => collect_dotted_callees_expr(&source.node, out),
                Stmt::Return(Some(e)) => collect_dotted_callees_expr(&e.node, out),
                Stmt::Return(None) | Stmt::Abort(_) | Stmt::Continue => {}
                Stmt::Leak(args) | Stmt::Plot { args } => {
                    for a in args {
                        collect_dotted_callees_expr(&a.value.node, out);
                    }
                }
                Stmt::Break(Some(e)) => collect_dotted_callees_expr(&e.node, out),
                Stmt::Break(None) => {}
                Stmt::Print(es) | Stmt::Log(es) => {
                    for e in es {
                        collect_dotted_callees_expr(&e.node, out);
                    }
                }
                Stmt::StepRound { round } => collect_dotted_callees_expr(&round.node, out),
                Stmt::Time { expr, iters, .. } => {
                    collect_dotted_callees_expr(&expr.node, out);
                    if let Some(i) = iters {
                        collect_dotted_callees_expr(&i.node, out);
                    }
                }
                Stmt::BigO { target, vary } => {
                    collect_dotted_callees_expr(&target.node, out);
                    for (_, e) in vary {
                        collect_dotted_callees_expr(&e.node, out);
                    }
                }
                Stmt::If {
                    cond,
                    then_branch,
                    else_branch,
                } => {
                    collect_dotted_callees_expr(&cond.node, out);
                    collect_dotted_callees_stmts(then_branch, out);
                    if let Some(eb) = else_branch {
                        collect_dotted_callees_stmts(eb, out);
                    }
                }
                Stmt::For { iter, body, .. } => {
                    collect_dotted_callees_expr(&iter.node, out);
                    collect_dotted_callees_stmts(body, out);
                }
                Stmt::While {
                    cond,
                    expected_iters,
                    body,
                } => {
                    collect_dotted_callees_expr(&cond.node, out);
                    if let Some(ei) = expected_iters {
                        collect_dotted_callees_expr(&ei.node, out);
                    }
                    collect_dotted_callees_stmts(body, out);
                }
                Stmt::Loop { body } => collect_dotted_callees_stmts(body, out),
                Stmt::Match { scrutinee, arms } => {
                    collect_dotted_callees_expr(&scrutinee.node, out);
                    for (_, ab) in arms {
                        collect_dotted_callees_stmts(ab, out);
                    }
                }
            }
        }
    }

    let mut impure = BTreeSet::new();
    for (name, bodies) in &fn_entries {
        if bodies
            .iter()
            .any(|(pset, body)| stmts_are_directly_impure(body, pset))
        {
            impure.insert(name.clone());
        }
    }
    // Transitive fixpoint: any fn calling an impure fn (across the union of all
    // homonymous bodies, including module-qualified calls) is also impure.
    loop {
        let mut added = false;
        for (name, bodies) in &fn_entries {
            if impure.contains(name) {
                continue;
            }
            let mut refs = BTreeSet::new();
            for (_, body) in bodies {
                collect_syntax_stmts_all_idents(body, &mut refs);
                collect_dotted_callees_stmts(body, &mut refs);
            }
            if refs.iter().any(|id| impure.contains(id)) {
                impure.insert(name.clone());
                added = true;
            }
        }
        if !added {
            break;
        }
    }
    impure
}

