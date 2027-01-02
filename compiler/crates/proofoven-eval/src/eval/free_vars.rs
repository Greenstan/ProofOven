use crate::value::Value;
use proofoven_syntax::{Expr, LambdaBody, Param, Pattern, PlaceStep, Spanned, Stmt};
use std::collections::BTreeSet;

pub(super) fn is_static_global_binding(v: &Value) -> bool {
    match v {
        Value::BuiltinFn(_) => true,
        Value::Map(m) => matches!(
            m.get("__type"),
            Some(Value::Str(t)) if t == "Namespace" || t == "Domain"
        ),
        _ => false,
    }
}

pub(super) fn collect_lambda_free_vars(body: &LambdaBody, params: &[Param], out: &mut BTreeSet<String>) {
    let mut bound = BTreeSet::new();
    for p in params {
        // DS:EXT-GW5-224: Capture free variables referenced in lambda parameter defaults.
        if let Some(default_expr) = &p.default {
            collect_expr_idents(&default_expr.node, &bound, out);
        }
        bound.insert(p.name.clone());
    }
    match body {
        LambdaBody::Expr(e) => collect_expr_idents(&e.node, &bound, out),
        LambdaBody::Block(stmts) => {
            for st in stmts {
                collect_stmt_idents(&st.node, &bound, out);
            }
        }
    }
}

fn collect_pattern_idents(pattern: &Pattern, bound: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    match pattern {
        Pattern::Index { base, index } => {
            if !bound.contains(base) {
                out.insert(base.clone());
            }
            collect_expr_idents(&index.node, bound, out);
        }
        Pattern::Field { base, .. } => {
            if !bound.contains(base) {
                out.insert(base.clone());
            }
        }
        Pattern::Place { root, steps } => {
            if !bound.contains(root) {
                out.insert(root.clone());
            }
            for step in steps {
                if let PlaceStep::Index(index) = step {
                    collect_expr_idents(&index.node, bound, out);
                }
            }
        }
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                collect_pattern_idents(p, bound, out);
            }
        }
        Pattern::Literal(e) => collect_expr_idents(&e.node, bound, out),
        Pattern::Ident(_) | Pattern::Wildcard => {}
    }
}

fn collect_stmt_idents(stmt: &Stmt, bound: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    match stmt {
        Stmt::Assign { value, pattern, .. } => {
            collect_expr_idents(&value.node, bound, out);
            collect_pattern_idents(pattern, bound, out);
        }
        Stmt::Sample { dist, .. } => collect_expr_idents(&dist.node, bound, out),
        Stmt::Recv { source, .. } => collect_expr_idents(&source.node, bound, out),
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            collect_expr_idents(&cond.node, bound, out)
        }
        Stmt::Print(es) | Stmt::Log(es) => {
            for e in es {
                collect_expr_idents(&e.node, bound, out);
            }
        }
        Stmt::Output(e) | Stmt::Deliver { msg: e, .. } | Stmt::Send { msg: e, .. } | Stmt::Yield(e) | Stmt::Expr(e) | Stmt::StepRound { round: e } => {
            collect_expr_idents(&e.node, bound, out)
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => collect_expr_idents(&e.node, bound, out),
        Stmt::Leak(args) => {
            for a in args {
                collect_expr_idents(&a.value.node, bound, out);
            }
        }
        Stmt::For { iter, body, .. } => {
            collect_expr_idents(&iter.node, bound, out);
            for st in body {
                collect_stmt_idents(&st.node, bound, out);
            }
        }
        Stmt::While { cond, body, .. } => {
            collect_expr_idents(&cond.node, bound, out);
            for st in body {
                collect_stmt_idents(&st.node, bound, out);
            }
        }
        Stmt::Loop { body } => {
            for st in body {
                collect_stmt_idents(&st.node, bound, out);
            }
        }
        Stmt::If { cond, then_branch, else_branch } => {
            collect_expr_idents(&cond.node, bound, out);
            for st in then_branch {
                collect_stmt_idents(&st.node, bound, out);
            }
            if let Some(eb) = else_branch {
                for st in eb {
                    collect_stmt_idents(&st.node, bound, out);
                }
            }
        }
        Stmt::Match { scrutinee, arms } => {
            collect_expr_idents(&scrutinee.node, bound, out);
            for (_, body) in arms {
                for st in body {
                    collect_stmt_idents(&st.node, bound, out);
                }
            }
        }
        _ => {}
    }
}

fn collect_expr_idents(expr: &Expr, bound: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(n) => {
            if !bound.contains(n) {
                out.insert(n.clone());
            }
        }
        Expr::Unary { expr, .. } | Expr::InlineSample(expr) | Expr::Card(expr) | Expr::Prob(expr) => {
            collect_expr_idents(&expr.node, bound, out);
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_idents(&lhs.node, bound, out);
            collect_expr_idents(&rhs.node, bound, out);
        }
        Expr::Call { callee, using, args } => {
            collect_expr_idents(&callee.node, bound, out);
            for (_, v) in using {
                collect_expr_idents(&v.node, bound, out);
            }
            for a in args {
                collect_expr_idents(&a.value.node, bound, out);
            }
        }
        Expr::Field { base, .. } => collect_expr_idents(&base.node, bound, out),
        Expr::Index { base, index } => {
            collect_expr_idents(&base.node, bound, out);
            collect_expr_idents(&index.node, bound, out);
        }
        Expr::Slice {
            base, start, end, ..
        } => {
            collect_expr_idents(&base.node, bound, out);
            if let Some(s) = start {
                collect_expr_idents(&s.node, bound, out);
            }
            if let Some(e) = end {
                collect_expr_idents(&e.node, bound, out);
            }
        }
        Expr::Range { start, end, .. } => {
            collect_expr_idents(&start.node, bound, out);
            collect_expr_idents(&end.node, bound, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_expr_idents(&x.node, bound, out);
            }
        }
        Expr::Map(pairs) => {
            for (k, v) in pairs {
                collect_expr_idents(&k.node, bound, out);
                collect_expr_idents(&v.node, bound, out);
            }
        }
        Expr::ListComp { elem, iter, filter, .. } | Expr::SetComp { elem, iter, filter, .. } => {
            collect_expr_idents(&elem.node, bound, out);
            collect_expr_idents(&iter.node, bound, out);
            if let Some(f) = filter {
                collect_expr_idents(&f.node, bound, out);
            }
        }
        Expr::Lambda { params, body } => {
            let mut inner = bound.clone();
            for p in params {
                if let Some(default_expr) = &p.default {
                    collect_expr_idents(&default_expr.node, &inner, out);
                }
                inner.insert(p.name.clone());
            }
            match body {
                LambdaBody::Expr(e) => collect_expr_idents(&e.node, &inner, out),
                LambdaBody::Block(stmts) => {
                    for st in stmts {
                        collect_stmt_idents(&st.node, &inner, out);
                    }
                }
            }
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            collect_expr_idents(&cond.node, bound, out);
            collect_expr_idents(&then_expr.node, bound, out);
            collect_expr_idents(&else_expr.node, bound, out);
        }
        Expr::Realizes { proto, func } => {
            collect_expr_idents(&proto.node, bound, out);
            collect_expr_idents(&func.node, bound, out);
        }
        Expr::Indiff { construction, ideal, simulator } => {
            collect_expr_idents(&construction.node, bound, out);
            collect_expr_idents(&ideal.node, bound, out);
            if let Some(sim) = simulator {
                collect_expr_idents(&sim.node, bound, out);
            }
        }
        _ => {}
    }
}

pub(super) fn stmts_contain_yield(stmts: &[Spanned<Stmt>]) -> bool {
    for st in stmts {
        match &st.node {
            Stmt::Yield(_) => return true,
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                if stmts_contain_yield(body) {
                    return true;
                }
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                if stmts_contain_yield(then_branch)
                    || else_branch
                        .as_ref()
                        .is_some_and(|eb| stmts_contain_yield(eb))
                {
                    return true;
                }
            }
            Stmt::Match { arms, .. } => {
                if arms.iter().any(|(_, b)| stmts_contain_yield(b)) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}
