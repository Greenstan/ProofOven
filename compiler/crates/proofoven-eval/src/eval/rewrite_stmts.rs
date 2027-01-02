use super::rewrite_types::{collect_pattern_bindings, rewrite_params, rewrite_pattern_exprs, rewrite_type_expr};
use proofoven_syntax::{Expr, InputBind, InputBindKind, LambdaBody, ProtoStmt, Spanned, Stmt};
use std::collections::{BTreeMap, HashSet};

pub(super) fn rewrite_stmts(
    stmts: &mut [Spanned<Stmt>],
    siblings: &BTreeMap<String, String>,
    shadowed: &mut HashSet<String>,
) {
    for st in stmts {
        rewrite_stmt(st, siblings, shadowed);
    }
}

pub(super) fn rewrite_stmt(
    stmt: &mut Spanned<Stmt>,
    siblings: &BTreeMap<String, String>,
    shadowed: &mut HashSet<String>,
) {
    match &mut stmt.node {
        Stmt::Assign { pattern, ty, value } => {
            rewrite_expr(value, siblings, shadowed);
            if let Some(t) = ty.as_mut() {
                rewrite_type_expr(t, siblings);
            }
            rewrite_pattern_exprs(pattern, siblings, shadowed);
            collect_pattern_bindings(pattern, shadowed);
        }
        Stmt::Sample { pattern, ty, dist } => {
            rewrite_expr(dist, siblings, shadowed);
            if let Some(t) = ty.as_mut() {
                rewrite_type_expr(t, siblings);
            }
            rewrite_pattern_exprs(pattern, siblings, shadowed);
            collect_pattern_bindings(pattern, shadowed);
        }
        Stmt::Recv {
            pattern,
            ty,
            source,
            ..
        } => {
            rewrite_expr(source, siblings, shadowed);
            if let Some(t) = ty.as_mut() {
                rewrite_type_expr(t, siblings);
            }
            rewrite_pattern_exprs(pattern, siblings, shadowed);
            collect_pattern_bindings(pattern, shadowed);
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            rewrite_expr(cond, siblings, shadowed);
        }
        Stmt::Print(xs) | Stmt::Log(xs) => {
            for x in xs {
                rewrite_expr(x, siblings, shadowed);
            }
        }
        Stmt::Output(e)
        | Stmt::Deliver { msg: e, .. }
        | Stmt::Send { msg: e, .. }
        | Stmt::Yield(e)
        | Stmt::StepRound { round: e }
        | Stmt::Expr(e) => {
            rewrite_expr(e, siblings, shadowed);
        }
        Stmt::Leak(args) | Stmt::Plot { args } => {
            for a in args {
                rewrite_expr(&mut a.value, siblings, shadowed);
            }
        }
        Stmt::Return(opt) | Stmt::Break(opt) => {
            if let Some(e) = opt {
                rewrite_expr(e, siblings, shadowed);
            }
        }
        Stmt::Abort(_) | Stmt::Continue => {}
        Stmt::For { var, iter, body } => {
            rewrite_expr(iter, siblings, shadowed);
            let mut inner = shadowed.clone();
            collect_pattern_bindings(var, &mut inner);
            rewrite_stmts(body, siblings, &mut inner);
        }
        Stmt::While {
            cond,
            expected_iters,
            body,
        } => {
            rewrite_expr(cond, siblings, shadowed);
            if let Some(ei) = expected_iters {
                rewrite_expr(ei, siblings, shadowed);
            }
            let mut inner = shadowed.clone();
            rewrite_stmts(body, siblings, &mut inner);
        }
        Stmt::Loop { body } => {
            let mut inner = shadowed.clone();
            rewrite_stmts(body, siblings, &mut inner);
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            rewrite_expr(cond, siblings, shadowed);
            let mut then_shadowed = shadowed.clone();
            rewrite_stmts(then_branch, siblings, &mut then_shadowed);
            if let Some(eb) = else_branch {
                let mut else_shadowed = shadowed.clone();
                rewrite_stmts(eb, siblings, &mut else_shadowed);
                for name in then_shadowed.intersection(&else_shadowed) {
                    shadowed.insert(name.clone());
                }
            }
        }
        Stmt::Match { scrutinee, arms } => {
            rewrite_expr(scrutinee, siblings, shadowed);
            for (pat, arm_body) in arms {
                rewrite_pattern_exprs(pat, siblings, shadowed);
                let mut inner = shadowed.clone();
                collect_pattern_bindings(pat, &mut inner);
                rewrite_stmts(arm_body, siblings, &mut inner);
            }
        }
        Stmt::Time { expr, iters, .. } => {
            rewrite_expr(expr, siblings, shadowed);
            if let Some(it) = iters {
                rewrite_expr(it, siblings, shadowed);
            }
        }
        Stmt::BigO { target, vary } => {
            rewrite_expr(target, siblings, shadowed);
            for (_, e) in vary {
                rewrite_expr(e, siblings, shadowed);
            }
        }
    }
}

pub(super) fn rewrite_expr(
    expr: &mut Spanned<Expr>,
    siblings: &BTreeMap<String, String>,
    shadowed: &HashSet<String>,
) {
    match &mut expr.node {
        Expr::Ident(name) => {
            if !shadowed.contains(name.as_str()) {
                if let Some(mangled) = siblings.get(name.as_str()) {
                    *name = mangled.clone();
                } else if let Some((prefix, suffix)) = name
                    .strip_prefix("Z_")
                    .map(|s| ("Z_", s))
                    .or_else(|| name.strip_prefix("F_").map(|s| ("F_", s)))
                {
                    if !suffix.is_empty() && !shadowed.contains(suffix) {
                        if let Some(mangled) = siblings.get(suffix) {
                            *name = format!("{prefix}{mangled}");
                        }
                    }
                }
            }
        }
        Expr::Unary { expr: inner, .. }
        | Expr::InlineSample(inner)
        | Expr::Card(inner)
        | Expr::Prob(inner) => {
            rewrite_expr(inner, siblings, shadowed);
        }
        Expr::Binary { lhs, rhs, .. } => {
            rewrite_expr(lhs, siblings, shadowed);
            rewrite_expr(rhs, siblings, shadowed);
        }
        Expr::Call {
            callee,
            using,
            args,
        } => {
            rewrite_expr(callee, siblings, shadowed);
            for (_, v) in using {
                rewrite_expr(v, siblings, shadowed);
            }
            for a in args {
                rewrite_expr(&mut a.value, siblings, shadowed);
            }
        }
        Expr::Field { base, .. } => {
            rewrite_expr(base, siblings, shadowed);
        }
        Expr::Index { base, index } => {
            rewrite_expr(base, siblings, shadowed);
            rewrite_expr(index, siblings, shadowed);
        }
        Expr::Slice {
            base, start, end, ..
        } => {
            rewrite_expr(base, siblings, shadowed);
            if let Some(s) = start {
                rewrite_expr(s, siblings, shadowed);
            }
            if let Some(e) = end {
                rewrite_expr(e, siblings, shadowed);
            }
        }
        Expr::Range { start, end, .. } => {
            rewrite_expr(start, siblings, shadowed);
            rewrite_expr(end, siblings, shadowed);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                rewrite_expr(x, siblings, shadowed);
            }
        }
        Expr::Map(pairs) => {
            for (k, v) in pairs {
                rewrite_expr(k, siblings, shadowed);
                rewrite_expr(v, siblings, shadowed);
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
            rewrite_expr(iter, siblings, shadowed);
            let mut inner = shadowed.clone();
            collect_pattern_bindings(var, &mut inner);
            rewrite_expr(elem, siblings, &inner);
            if let Some(f) = filter {
                rewrite_expr(f, siblings, &inner);
            }
        }
        Expr::Lambda { params, body } => {
            let mut inner = shadowed.clone();
            rewrite_params(params, siblings, &mut inner);
            match body {
                LambdaBody::Expr(e) => rewrite_expr(e, siblings, &inner),
                LambdaBody::Block(stmts) => rewrite_stmts(stmts, siblings, &mut inner),
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            rewrite_expr(cond, siblings, shadowed);
            rewrite_expr(then_expr, siblings, shadowed);
            rewrite_expr(else_expr, siblings, shadowed);
        }
        Expr::Realizes { proto, func } => {
            rewrite_expr(proto, siblings, shadowed);
            rewrite_expr(func, siblings, shadowed);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            rewrite_expr(construction, siblings, shadowed);
            rewrite_expr(ideal, siblings, shadowed);
            if let Some(sim) = simulator {
                rewrite_expr(sim, siblings, shadowed);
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

pub(super) fn rewrite_proto_stmts(
    stmts: &mut [Spanned<ProtoStmt>],
    siblings: &BTreeMap<String, String>,
    shadowed: &mut HashSet<String>,
) {
    for ps in stmts {
        match &mut ps.node {
            ProtoStmt::State(inits) => {
                for (name, expr) in inits {
                    rewrite_expr(expr, siblings, shadowed);
                    shadowed.insert(name.clone());
                }
            }
            ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                rewrite_proto_stmts(body, siblings, shadowed);
            }
            ProtoStmt::LoopRound { var, range, body } => {
                rewrite_expr(range, siblings, shadowed);
                let mut inner = shadowed.clone();
                inner.insert(var.clone());
                rewrite_proto_stmts(body, siblings, &mut inner);
            }
            ProtoStmt::PartyBlock { body, .. } => {
                rewrite_stmts(body, siblings, shadowed);
            }
            ProtoStmt::SendArrow { msg, .. } => {
                rewrite_expr(msg, siblings, shadowed);
            }
            ProtoStmt::OnHandler {
                args, guard, body, ..
            } => {
                for a in args {
                    rewrite_expr(a, siblings, shadowed);
                }
                if let Some(g) = guard {
                    rewrite_expr(g, siblings, shadowed);
                }
                let mut inner = shadowed.clone();
                rewrite_stmts(body, siblings, &mut inner);
            }
            ProtoStmt::Stmt(st) => {
                let mut sp = Spanned::new(st.clone(), ps.span);
                rewrite_stmt(&mut sp, siblings, shadowed);
                *st = sp.node;
            }
        }
    }
}

pub(super) fn rewrite_input_binds(
    inputs: &mut [Spanned<InputBind>],
    siblings: &BTreeMap<String, String>,
    shadowed: &HashSet<String>,
) {
    for bind in inputs {
        if let Some(idx) = bind.node.index.as_mut() {
            rewrite_expr(idx, siblings, shadowed);
        }
        match &mut bind.node.kind {
            InputBindKind::Exact(e) | InputBindKind::Generator(e) => {
                rewrite_expr(e, siblings, shadowed);
            }
            InputBindKind::Coins { value: e, round, .. } => {
                rewrite_expr(e, siblings, shadowed);
                if let Some(r) = round {
                    rewrite_expr(r, siblings, shadowed);
                }
            }
            InputBindKind::Random { dist, constraint } => {
                rewrite_expr(dist, siblings, shadowed);
                if let Some(c) = constraint {
                    let mut inner = shadowed.clone();
                    if let Some(leaf) = bind.node.target.last() {
                        inner.insert(leaf.clone());
                    }
                    rewrite_expr(c, siblings, &inner);
                }
            }
        }
    }
}
