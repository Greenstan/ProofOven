use proofoven_syntax::*;

pub(super) fn push_token(out: &mut Vec<String>, s: &str) {
    if !s.is_empty() {
        out.push(s.to_string());
    }
}

pub(super) fn collect_attrs_tokens(attrs: &[Attr], out: &mut Vec<String>) {
    for a in attrs {
        push_token(out, &a.name);
        for arg in &a.args {
            if let Some(n) = &arg.name {
                push_token(out, n);
            }
            collect_expr_tokens(&arg.value.node, out);
        }
    }
}

pub(super) fn collect_type_tokens(ty: &TypeExpr, out: &mut Vec<String>) {
    match ty {
        TypeExpr::Named { path, args } => {
            for p in path {
                push_token(out, p);
            }
            if path.len() > 1 {
                push_token(out, &path.join("."));
            }
            for a in args {
                collect_type_arg_tokens(a, out);
            }
        }
        TypeExpr::Bits(Some(e)) | TypeExpr::Word(e) => collect_expr_tokens(&e.node, out),
        TypeExpr::Bits(None) => {}
        TypeExpr::Array { elem, len } => {
            collect_type_tokens(elem, out);
            if let Some(l) = len {
                collect_expr_tokens(&l.node, out);
            }
        }
        TypeExpr::Tuple(ts) => {
            for t in ts {
                collect_type_tokens(t, out);
            }
        }
        TypeExpr::Fn { params, ret } => {
            for p in params {
                collect_type_tokens(p, out);
            }
            collect_type_tokens(ret, out);
        }
        TypeExpr::Circuit { input, output } => {
            collect_type_tokens(input, out);
            collect_type_tokens(output, out);
        }
        TypeExpr::Share { inner, threshold } => {
            collect_type_tokens(inner, out);
            collect_expr_tokens(&threshold.node, out);
        }
    }
}

fn collect_type_arg_tokens(arg: &TypeArg, out: &mut Vec<String>) {
    match arg {
        TypeArg::Type(t) => collect_type_tokens(t, out),
        TypeArg::Expr(e) => collect_expr_tokens(&e.node, out),
        TypeArg::Named { name, value } => {
            push_token(out, name);
            collect_type_arg_tokens(value, out);
        }
        TypeArg::Star => {}
    }
}

pub(super) fn collect_params_tokens(params: &[Param], out: &mut Vec<String>) {
    for p in params {
        push_token(out, &p.name);
        if let Some(ty) = &p.ty {
            collect_type_tokens(ty, out);
        }
        if let Some(def) = &p.default {
            collect_expr_tokens(&def.node, out);
        }
    }
}

fn collect_pattern_tokens(pat: &Pattern, out: &mut Vec<String>) {
    match pat {
        Pattern::Ident(s) => push_token(out, s),
        Pattern::Wildcard => {}
        Pattern::Tuple(ps) => {
            for p in ps {
                collect_pattern_tokens(p, out);
            }
        }
        Pattern::Index { base, index } => {
            push_token(out, base);
            collect_expr_tokens(&index.node, out);
        }
        Pattern::Field { base, field } => {
            push_token(out, base);
            push_token(out, field);
            push_token(out, &format!("{base}.{field}"));
        }
        Pattern::Place { root, steps } => {
            push_token(out, root);
            let mut dotted = Some(root.clone());
            for step in steps {
                match step {
                    PlaceStep::Index(index) => {
                        dotted = None;
                        collect_expr_tokens(&index.node, out);
                    }
                    PlaceStep::Field(field) => {
                        push_token(out, field);
                        if let Some(prefix) = &mut dotted {
                            prefix.push('.');
                            prefix.push_str(field);
                            push_token(out, prefix);
                        }
                    }
                }
            }
        }
        Pattern::Literal(e) => collect_expr_tokens(&e.node, out),
        Pattern::Constructor { name, args } => {
            push_token(out, name);
            for a in args {
                collect_pattern_tokens(a, out);
            }
        }
    }
}

fn field_chain(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(s) => Some(s.clone()),
        Expr::Field { base, field } => Some(format!("{}.{field}", field_chain(&base.node)?)),
        _ => None,
    }
}

pub(super) fn collect_expr_tokens(expr: &Expr, out: &mut Vec<String>) {
    match expr {
        Expr::Int(n) => push_token(out, &n.to_string()),
        Expr::BigInt(s) => push_token(out, s),
        Expr::Float(f) => push_token(out, &f.to_string()),
        Expr::Bool(b) => push_token(out, if *b { "true" } else { "false" }),
        Expr::Str(s) => push_token(out, s),
        Expr::Bits { raw, .. } => push_token(out, raw),
        Expr::HexBytes(_) => {}
        Expr::Ident(s) => push_token(out, s),
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => collect_expr_tokens(&expr.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_tokens(&lhs.node, out);
            collect_expr_tokens(&rhs.node, out);
        }
        Expr::Call {
            callee,
            using,
            args,
        } => {
            collect_expr_tokens(&callee.node, out);
            for (k, v) in using {
                push_token(out, k);
                collect_expr_tokens(&v.node, out);
            }
            for a in args {
                if let Some(n) = &a.name {
                    push_token(out, n);
                }
                collect_expr_tokens(&a.value.node, out);
            }
        }
        Expr::Field { base, field } => {
            if let Some(chain) = field_chain(expr) {
                push_token(out, &chain);
            }
            collect_expr_tokens(&base.node, out);
            push_token(out, field);
        }
        Expr::Index { base, index } => {
            collect_expr_tokens(&base.node, out);
            collect_expr_tokens(&index.node, out);
        }
        Expr::Slice {
            base, start, end, ..
        } => {
            collect_expr_tokens(&base.node, out);
            if let Some(s) = start {
                collect_expr_tokens(&s.node, out);
            }
            if let Some(e) = end {
                collect_expr_tokens(&e.node, out);
            }
        }
        Expr::Range { start, end, .. } => {
            collect_expr_tokens(&start.node, out);
            collect_expr_tokens(&end.node, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_expr_tokens(&x.node, out);
            }
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                collect_expr_tokens(&k.node, out);
                collect_expr_tokens(&v.node, out);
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
            collect_expr_tokens(&elem.node, out);
            collect_pattern_tokens(var, out);
            collect_expr_tokens(&iter.node, out);
            if let Some(f) = filter {
                collect_expr_tokens(&f.node, out);
            }
        }
        Expr::Lambda { params, body } => {
            collect_params_tokens(params, out);
            match body {
                LambdaBody::Expr(e) => collect_expr_tokens(&e.node, out),
                LambdaBody::Block(ss) => collect_stmts_tokens(ss, out),
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_expr_tokens(&cond.node, out);
            collect_expr_tokens(&then_expr.node, out);
            collect_expr_tokens(&else_expr.node, out);
        }
        Expr::Realizes { proto, func } => {
            collect_expr_tokens(&proto.node, out);
            collect_expr_tokens(&func.node, out);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            collect_expr_tokens(&construction.node, out);
            collect_expr_tokens(&ideal.node, out);
            if let Some(sim) = simulator {
                collect_expr_tokens(&sim.node, out);
            }
        }
    }
}

pub(super) fn collect_stmts_tokens(stmts: &[Spanned<Stmt>], out: &mut Vec<String>) {
    for st in stmts {
        collect_stmt_tokens(&st.node, out);
    }
}

pub(super) fn collect_stmt_tokens(stmt: &Stmt, out: &mut Vec<String>) {
    match stmt {
        Stmt::Assign { pattern, ty, value } => {
            collect_pattern_tokens(pattern, out);
            if let Some(t) = ty {
                collect_type_tokens(t, out);
            }
            collect_expr_tokens(&value.node, out);
        }
        Stmt::Sample { pattern, ty, dist } => {
            collect_pattern_tokens(pattern, out);
            if let Some(t) = ty {
                collect_type_tokens(t, out);
            }
            collect_expr_tokens(&dist.node, out);
        }
        Stmt::Recv {
            pattern,
            ty,
            source,
            ..
        } => {
            collect_pattern_tokens(pattern, out);
            if let Some(t) = ty {
                collect_type_tokens(t, out);
            }
            collect_expr_tokens(&source.node, out);
        }
        Stmt::Verify { cond, abort_msg } => {
            collect_expr_tokens(&cond.node, out);
            if let Some(m) = abort_msg {
                push_token(out, m);
            }
        }
        Stmt::Assert { cond, msg } => {
            collect_expr_tokens(&cond.node, out);
            if let Some(m) = msg {
                push_token(out, m);
            }
        }
        Stmt::Print(xs) | Stmt::Log(xs) => {
            for x in xs {
                collect_expr_tokens(&x.node, out);
            }
        }
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) | Stmt::StepRound { round: e } => {
            collect_expr_tokens(&e.node, out);
        }
        Stmt::Deliver { party, msg } => {
            push_token(out, party);
            collect_expr_tokens(&msg.node, out);
        }
        Stmt::Leak(args) | Stmt::Plot { args } => {
            for a in args {
                if let Some(n) = &a.name {
                    push_token(out, n);
                }
                collect_expr_tokens(&a.value.node, out);
            }
        }
        Stmt::Send { msg, to } => {
            collect_expr_tokens(&msg.node, out);
            push_token(out, to);
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => collect_expr_tokens(&e.node, out),
        Stmt::Return(None) | Stmt::Break(None) | Stmt::Continue => {}
        Stmt::Abort(Some(m)) => push_token(out, m),
        Stmt::Abort(None) => {}
        Stmt::For { var, iter, body } => {
            collect_pattern_tokens(var, out);
            collect_expr_tokens(&iter.node, out);
            collect_stmts_tokens(body, out);
        }
        Stmt::While {
            cond,
            expected_iters,
            body,
        } => {
            collect_expr_tokens(&cond.node, out);
            if let Some(ei) = expected_iters {
                collect_expr_tokens(&ei.node, out);
            }
            collect_stmts_tokens(body, out);
        }
        Stmt::Loop { body } => collect_stmts_tokens(body, out),
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_expr_tokens(&cond.node, out);
            collect_stmts_tokens(then_branch, out);
            if let Some(eb) = else_branch {
                collect_stmts_tokens(eb, out);
            }
        }
        Stmt::Match { scrutinee, arms } => {
            collect_expr_tokens(&scrutinee.node, out);
            for (pat, body) in arms {
                collect_pattern_tokens(pat, out);
                collect_stmts_tokens(body, out);
            }
        }
        Stmt::Time {
            expr,
            iters,
            device,
        } => {
            collect_expr_tokens(&expr.node, out);
            if let Some(it) = iters {
                collect_expr_tokens(&it.node, out);
            }
            if let Some(d) = device {
                push_token(out, d);
            }
        }
        Stmt::BigO { target, vary } => {
            collect_expr_tokens(&target.node, out);
            for (k, v) in vary {
                push_token(out, k);
                collect_expr_tokens(&v.node, out);
            }
        }
    }
}

pub(super) fn collect_proto_stmts_tokens(stmts: &[Spanned<ProtoStmt>], out: &mut Vec<String>) {
    for item in stmts {
        match &item.node {
            ProtoStmt::State(fields) => {
                for (k, v) in fields {
                    push_token(out, k);
                    collect_expr_tokens(&v.node, out);
                }
            }
            ProtoStmt::ManualRound { body, .. } => collect_proto_stmts_tokens(body, out),
            ProtoStmt::LoopRound { var, range, body } => {
                push_token(out, var);
                collect_expr_tokens(&range.node, out);
                collect_proto_stmts_tokens(body, out);
            }
            ProtoStmt::Phase { name, body } => {
                push_token(out, name);
                collect_proto_stmts_tokens(body, out);
            }
            ProtoStmt::PartyBlock { party, body } => {
                push_token(out, party);
                collect_stmts_tokens(body, out);
            }
            ProtoStmt::SendArrow { from, to, msg } => {
                push_token(out, from);
                push_token(out, to);
                collect_expr_tokens(&msg.node, out);
            }
            ProtoStmt::OnHandler {
                trigger,
                args,
                guard,
                body,
            } => {
                push_token(out, trigger);
                for a in args {
                    collect_expr_tokens(&a.node, out);
                }
                if let Some(g) = guard {
                    collect_expr_tokens(&g.node, out);
                }
                collect_stmts_tokens(body, out);
            }
            ProtoStmt::Stmt(s) => collect_stmt_tokens(s, out),
        }
    }
}

pub(super) fn collect_game_patches_tokens(patches: &[Spanned<GamePatch>], out: &mut Vec<String>) {
    for p in patches {
        match &p.node {
            GamePatch::Replace {
                target,
                replacement,
            } => {
                collect_expr_tokens(&target.node, out);
                collect_expr_tokens(&replacement.node, out);
            }
            GamePatch::OnHandler {
                trigger,
                args,
                guard,
                body,
            } => {
                push_token(out, trigger);
                for a in args {
                    collect_expr_tokens(&a.node, out);
                }
                if let Some(g) = guard {
                    collect_expr_tokens(&g.node, out);
                }
                collect_stmts_tokens(body, out);
            }
            GamePatch::Stmt(s) => collect_stmt_tokens(s, out),
        }
    }
}

