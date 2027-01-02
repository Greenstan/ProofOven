use proofoven_syntax::*;

use crate::lower::collect_pattern_idents;

use super::inverse_resolve::StaticInverseAnalyzer;

impl<'a> StaticInverseAnalyzer<'a> {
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
            Expr::Slice { base, start, end, .. } => {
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
                Stmt::Sample { pattern, dist, .. } => {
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

    pub(super) fn walk_top_decls(&mut self, items: &[Spanned<TopDecl>]) {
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
                    // Kimi:RT-3-17: do not push fn name onto module/scheme prefix so sibling `f^-1`
                    // inside `module M: fn caller():` resolves to `M.f`, not `M.caller.f`.
                    self.walk_stmts(body);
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
