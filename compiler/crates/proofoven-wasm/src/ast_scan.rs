use proofoven_syntax::{Expr, LambdaBody, ProtoStmt, Spanned, Stmt, TopDecl};

pub(crate) fn ast_has_circuit_items(items: &[Spanned<TopDecl>]) -> bool {
    items.iter().any(|item| match &item.node {
        TopDecl::ZkTx { .. } => true,
        TopDecl::Fn { attrs, .. } => attrs.iter().any(|a| {
            matches!(
                a.name.to_ascii_lowercase().as_str(),
                "circuit" | "zk" | "r1cs" | "plonk" | "zk_circuit"
            )
        }),
        TopDecl::Protocol { attrs, .. } => attrs.iter().any(|a| {
            matches!(
                a.name.to_ascii_lowercase().as_str(),
                "circuit" | "zk_circuit" | "r1cs" | "plonk"
            )
        }),
        TopDecl::Module { body, .. }
        | TopDecl::Algebra { body, .. }
        | TopDecl::Scheme { body, .. }
        | TopDecl::Impl { body, .. } => ast_has_circuit_items(body),
        _ => false,
    })
}

pub(crate) fn ast_has_inline_tests_or_schemes(items: &[Spanned<TopDecl>]) -> bool {
    items.iter().any(|item| match &item.node {
        TopDecl::Test { .. } | TopDecl::Property { .. } | TopDecl::Scheme { .. } => true,
        TopDecl::Module { body, .. }
        | TopDecl::Algebra { body, .. }
        | TopDecl::Impl { body, .. } => ast_has_inline_tests_or_schemes(body),
        _ => false,
    })
}

fn expr_walk(expr: &Expr, pred: &mut impl FnMut(&Expr) -> bool) -> bool {
    if pred(expr) {
        return true;
    }
    match expr {
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => expr_walk(&expr.node, pred),
        Expr::Binary { lhs, rhs, .. } => {
            expr_walk(&lhs.node, pred) || expr_walk(&rhs.node, pred)
        }
        Expr::Call { callee, using, args } => {
            expr_walk(&callee.node, pred)
                || using.iter().any(|(_, e)| expr_walk(&e.node, pred))
                || args.iter().any(|a| expr_walk(&a.value.node, pred))
        }
        Expr::Field { base, .. } => expr_walk(&base.node, pred),
        Expr::Index { base, index } => {
            expr_walk(&base.node, pred) || expr_walk(&index.node, pred)
        }
        Expr::Slice {
            base, start, end, ..
        } => {
            expr_walk(&base.node, pred)
                || start.as_ref().is_some_and(|e| expr_walk(&e.node, pred))
                || end.as_ref().is_some_and(|e| expr_walk(&e.node, pred))
        }
        Expr::Range { start, end, .. } => {
            expr_walk(&start.node, pred) || expr_walk(&end.node, pred)
        }
        Expr::Tuple(elems) | Expr::List(elems) | Expr::Set(elems) => {
            elems.iter().any(|e| expr_walk(&e.node, pred))
        }
        Expr::Map(entries) => entries
            .iter()
            .any(|(k, v)| expr_walk(&k.node, pred) || expr_walk(&v.node, pred)),
        Expr::ListComp {
            elem, iter, filter, ..
        }
        | Expr::SetComp {
            elem, iter, filter, ..
        } => {
            expr_walk(&elem.node, pred)
                || expr_walk(&iter.node, pred)
                || filter.as_ref().is_some_and(|e| expr_walk(&e.node, pred))
        }
        Expr::Lambda { body, .. } => match body {
            LambdaBody::Expr(e) => expr_walk(&e.node, pred),
            LambdaBody::Block(stmts) => stmts_walk(stmts, pred),
        },
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_walk(&cond.node, pred)
                || expr_walk(&then_expr.node, pred)
                || expr_walk(&else_expr.node, pred)
        }
        Expr::Realizes { proto, func } => {
            expr_walk(&proto.node, pred) || expr_walk(&func.node, pred)
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            expr_walk(&construction.node, pred)
                || expr_walk(&ideal.node, pred)
                || simulator.as_ref().is_some_and(|e| expr_walk(&e.node, pred))
        }
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_)
        | Expr::Ident(_) => false,
    }
}

fn stmt_walk(stmt: &Stmt, pred: &mut impl FnMut(&Expr) -> bool) -> bool {
    match stmt {
        Stmt::Assign { value, .. } => expr_walk(&value.node, pred),
        Stmt::Sample { dist, .. } => expr_walk(&dist.node, pred),
        Stmt::Recv { source, .. } => expr_walk(&source.node, pred),
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => expr_walk(&cond.node, pred),
        Stmt::Print(es) | Stmt::Log(es) => es.iter().any(|e| expr_walk(&e.node, pred)),
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => expr_walk(&e.node, pred),
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => expr_walk(&msg.node, pred),
        Stmt::Leak(args) | Stmt::Plot { args } => {
            args.iter().any(|a| expr_walk(&a.value.node, pred))
        }
        Stmt::Return(opt) | Stmt::Break(opt) => {
            opt.as_ref().is_some_and(|e| expr_walk(&e.node, pred))
        }
        Stmt::For { iter, body, .. } => {
            expr_walk(&iter.node, pred) || stmts_walk(body, pred)
        }
        Stmt::While {
            cond,
            expected_iters,
            body,
        } => {
            expr_walk(&cond.node, pred)
                || expected_iters
                    .as_ref()
                    .is_some_and(|e| expr_walk(&e.node, pred))
                || stmts_walk(body, pred)
        }
        Stmt::Loop { body } => stmts_walk(body, pred),
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_walk(&cond.node, pred)
                || stmts_walk(then_branch, pred)
                || else_branch.as_ref().is_some_and(|b| stmts_walk(b, pred))
        }
        Stmt::Match { scrutinee, arms } => {
            expr_walk(&scrutinee.node, pred)
                || arms.iter().any(|(_, b)| stmts_walk(b, pred))
        }
        Stmt::StepRound { round } => expr_walk(&round.node, pred),
        Stmt::Time { expr, iters, .. } => {
            expr_walk(&expr.node, pred)
                || iters.as_ref().is_some_and(|e| expr_walk(&e.node, pred))
        }
        Stmt::BigO { target, vary } => {
            expr_walk(&target.node, pred)
                || vary.iter().any(|(_, e)| expr_walk(&e.node, pred))
        }
        Stmt::Abort(_) | Stmt::Continue => false,
    }
}

fn stmts_walk(stmts: &[Spanned<Stmt>], pred: &mut impl FnMut(&Expr) -> bool) -> bool {
    stmts.iter().any(|s| stmt_walk(&s.node, pred))
}

fn proto_stmts_walk(stmts: &[Spanned<ProtoStmt>], pred: &mut impl FnMut(&Expr) -> bool) -> bool {
    stmts.iter().any(|s| match &s.node {
        ProtoStmt::State(fields) => fields.iter().any(|(_, e)| expr_walk(&e.node, pred)),
        ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
            proto_stmts_walk(body, pred)
        }
        ProtoStmt::LoopRound { range, body, .. } => {
            expr_walk(&range.node, pred) || proto_stmts_walk(body, pred)
        }
        ProtoStmt::PartyBlock { body, .. } => stmts_walk(body, pred),
        ProtoStmt::SendArrow { msg, .. } => expr_walk(&msg.node, pred),
        ProtoStmt::OnHandler {
            args, guard, body, ..
        } => {
            args.iter().any(|e| expr_walk(&e.node, pred))
                || guard.as_ref().is_some_and(|e| expr_walk(&e.node, pred))
                || stmts_walk(body, pred)
        }
        ProtoStmt::Stmt(st) => stmt_walk(st, pred),
    })
}

pub(crate) fn ast_has_diff_construct(items: &[Spanned<TopDecl>]) -> bool {
    let mut is_diff_call = |e: &Expr| -> bool {
        if let Expr::Call { callee, .. } = e {
            match &callee.node {
                Expr::Ident(name) => name.eq_ignore_ascii_case("diff"),
                Expr::Field { field, .. } => field.eq_ignore_ascii_case("diff"),
                _ => false,
            }
        } else {
            false
        }
    };
    items.iter().any(|item| match &item.node {
        TopDecl::Protocol { body, oracles, .. } => {
            proto_stmts_walk(body, &mut is_diff_call)
                || oracles
                    .iter()
                    .any(|(_, e)| expr_walk(&e.node, &mut is_diff_call))
        }
        TopDecl::Module { body, .. }
        | TopDecl::Algebra { body, .. }
        | TopDecl::Scheme { body, .. }
        | TopDecl::Impl { body, .. } => ast_has_diff_construct(body),
        _ => false,
    })
}
