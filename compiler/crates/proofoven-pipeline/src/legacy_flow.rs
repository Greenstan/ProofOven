//! Pure AST identifier collection and protocol dataflow facts for legacy checks.

use proofoven_syntax::{Expr, LambdaBody, Pattern, ProtoStmt, Spanned, Stmt, TopDecl};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) fn collect_proto_stmts_bake<'a>(
    stmts: &'a [Spanned<ProtoStmt>],
    out: &mut Vec<&'a Stmt>,
) {
    for item in stmts {
        match &item.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_proto_stmts_bake(body, out),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                for s in body {
                    out.push(&s.node);
                }
            }
            ProtoStmt::Stmt(s) => out.push(s),
            ProtoStmt::State(_) | ProtoStmt::SendArrow { .. } => {}
        }
    }
}

pub(crate) fn collect_pattern_names(pat: &Pattern, out: &mut Vec<String>) {
    match pat {
        Pattern::Ident(name) => out.push(name.clone()),
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                collect_pattern_names(p, out);
            }
        }
        Pattern::Index { base, .. }
        | Pattern::Field { base, .. }
        | Pattern::Place { root: base, .. } => out.push(base.clone()),
        Pattern::Wildcard | Pattern::Literal(_) => {}
    }
}

pub(crate) fn expr_qualified_chain(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(name) => Some(name.clone()),
        Expr::Field { base, field } => {
            Some(format!("{}.{field}", expr_qualified_chain(&base.node)?))
        }
        _ => None,
    }
}

pub(crate) fn collect_expr_idents_bake(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(name) => {
            out.insert(name.clone());
        }
        Expr::Field { base, .. } => {
            if let Some(qname) = expr_qualified_chain(expr) {
                out.insert(qname);
            }
            collect_expr_idents_bake(&base.node, out);
        }
        Expr::Call {
            callee,
            using,
            args,
        } => {
            collect_expr_idents_bake(&callee.node, out);
            for (_, e) in using {
                collect_expr_idents_bake(&e.node, out);
            }
            for a in args {
                collect_expr_idents_bake(&a.value.node, out);
            }
        }
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => collect_expr_idents_bake(&expr.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_idents_bake(&lhs.node, out);
            collect_expr_idents_bake(&rhs.node, out);
        }
        Expr::Index { base, index } => {
            collect_expr_idents_bake(&base.node, out);
            collect_expr_idents_bake(&index.node, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_expr_idents_bake(&x.node, out);
            }
        }
        Expr::Map(pairs) => {
            for (k, v) in pairs {
                collect_expr_idents_bake(&k.node, out);
                collect_expr_idents_bake(&v.node, out);
            }
        }
        Expr::ListComp {
            elem, iter, filter, ..
        }
        | Expr::SetComp {
            elem, iter, filter, ..
        } => {
            collect_expr_idents_bake(&elem.node, out);
            collect_expr_idents_bake(&iter.node, out);
            if let Some(f) = filter {
                collect_expr_idents_bake(&f.node, out);
            }
        }
        Expr::Lambda {
            body: LambdaBody::Expr(e),
            ..
        } => collect_expr_idents_bake(&e.node, out),
        Expr::Lambda {
            body: LambdaBody::Block(stmts),
            ..
        } => {
            for s in stmts {
                collect_stmt_idents_bake(&s.node, out);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_expr_idents_bake(&cond.node, out);
            collect_expr_idents_bake(&then_expr.node, out);
            collect_expr_idents_bake(&else_expr.node, out);
        }
        Expr::Realizes { proto, func } => {
            collect_expr_idents_bake(&proto.node, out);
            collect_expr_idents_bake(&func.node, out);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            collect_expr_idents_bake(&construction.node, out);
            collect_expr_idents_bake(&ideal.node, out);
            if let Some(sim) = simulator {
                collect_expr_idents_bake(&sim.node, out);
            }
        }
        _ => {}
    }
}

pub(crate) fn collect_stmt_idents_bake(stmt: &Stmt, out: &mut BTreeSet<String>) {
    match stmt {
        Stmt::Assign { value, .. } => collect_expr_idents_bake(&value.node, out),
        Stmt::Sample { dist, .. } => collect_expr_idents_bake(&dist.node, out),
        Stmt::Recv { source, .. } => collect_expr_idents_bake(&source.node, out),
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            collect_expr_idents_bake(&cond.node, out);
        }
        Stmt::Print(xs) | Stmt::Log(xs) => {
            for x in xs {
                collect_expr_idents_bake(&x.node, out);
            }
        }
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
            collect_expr_idents_bake(&e.node, out);
        }
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            collect_expr_idents_bake(&msg.node, out);
        }
        Stmt::Leak(args) => {
            for a in args {
                collect_expr_idents_bake(&a.value.node, out);
            }
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
            collect_expr_idents_bake(&e.node, out);
        }
        Stmt::For { iter, body, .. } => {
            collect_expr_idents_bake(&iter.node, out);
            for s in body {
                collect_stmt_idents_bake(&s.node, out);
            }
        }
        Stmt::While { cond, body, .. } => {
            collect_expr_idents_bake(&cond.node, out);
            for s in body {
                collect_stmt_idents_bake(&s.node, out);
            }
        }
        Stmt::Loop { body } => {
            for s in body {
                collect_stmt_idents_bake(&s.node, out);
            }
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_expr_idents_bake(&cond.node, out);
            for s in then_branch {
                collect_stmt_idents_bake(&s.node, out);
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    collect_stmt_idents_bake(&s.node, out);
                }
            }
        }
        Stmt::Match { scrutinee, arms } => {
            collect_expr_idents_bake(&scrutinee.node, out);
            for (_, body) in arms {
                for s in body {
                    collect_stmt_idents_bake(&s.node, out);
                }
            }
        }
        _ => {}
    }
}

pub(crate) fn unqualified_decl_name(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

fn join_mod_name(prefix: &str, name: &str) -> String {
    if prefix.is_empty() {
        name.to_string()
    } else {
        format!("{prefix}.{name}")
    }
}

fn find_protocol_body_exact<'a>(
    items: &'a [Spanned<TopDecl>],
    mod_prefix: &str,
    target_name: &str,
) -> Option<&'a [Spanned<ProtoStmt>]> {
    for item in items {
        match &item.node {
            TopDecl::Protocol { name, body, .. }
                if join_mod_name(mod_prefix, name) == target_name =>
            {
                return Some(body.as_slice());
            }
            TopDecl::Module { name, body, .. } => {
                let next_prefix = join_mod_name(mod_prefix, name);
                if let Some(found) = find_protocol_body_exact(body, &next_prefix, target_name) {
                    return Some(found);
                }
            }
            TopDecl::Scheme { body, .. } | TopDecl::Impl { body, .. } => {
                if let Some(found) = find_protocol_body_exact(body, mod_prefix, target_name) {
                    return Some(found);
                }
            }
            _ => {}
        }
    }
    None
}

fn collect_protocol_bodies_by_short<'a>(
    items: &'a [Spanned<TopDecl>],
    short_name: &str,
    out: &mut Vec<&'a [Spanned<ProtoStmt>]>,
) {
    for item in items {
        match &item.node {
            TopDecl::Protocol { name, body, .. } if name == short_name => {
                out.push(body.as_slice());
            }
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => {
                collect_protocol_bodies_by_short(body, short_name, out);
            }
            _ => {}
        }
    }
}

pub(crate) fn find_protocol_body<'a>(
    items: &'a [Spanned<TopDecl>],
    target_name: &str,
) -> Option<&'a [Spanned<ProtoStmt>]> {
    if let Some(exact) = find_protocol_body_exact(items, "", target_name) {
        return Some(exact);
    }
    if !target_name.contains('.') {
        let mut matches = Vec::new();
        collect_protocol_bodies_by_short(items, target_name, &mut matches);
        if matches.len() == 1 {
            return matches.into_iter().next();
        }
    }
    None
}

fn find_protocol_qualified_by_span(
    items: &[Spanned<TopDecl>],
    mod_prefix: &str,
    short_name: &str,
    target_span: proofoven_syntax::Span,
) -> Option<String> {
    for item in items {
        match &item.node {
            TopDecl::Protocol { name, .. }
                if name == short_name
                    && item.span.start <= target_span.start
                    && target_span.end <= item.span.end =>
            {
                return Some(join_mod_name(mod_prefix, name));
            }
            TopDecl::Module { name, body, .. } => {
                let next_prefix = join_mod_name(mod_prefix, name);
                if let Some(found) =
                    find_protocol_qualified_by_span(body, &next_prefix, short_name, target_span)
                {
                    return Some(found);
                }
            }
            TopDecl::Scheme { body, .. } | TopDecl::Impl { body, .. } => {
                if let Some(found) =
                    find_protocol_qualified_by_span(body, mod_prefix, short_name, target_span)
                {
                    return Some(found);
                }
            }
            _ => {}
        }
    }
    None
}

pub(crate) fn resolve_canonical_protocol_name(
    ast: &proofoven_syntax::SourceFile,
    ir: &proofoven_ir::TypedIr,
    raw_name: &str,
    span: proofoven_syntax::Span,
) -> String {
    if ir.proto_items.iter().any(|p| p.name == raw_name) {
        return raw_name.to_string();
    }
    if !raw_name.contains('.') {
        let mut matches = ir
            .proto_items
            .iter()
            .filter(|p| unqualified_decl_name(&p.name) == raw_name);
        if let Some(first) = matches.next() {
            if matches.next().is_none() {
                return first.name.clone();
            }
            if let Some(by_span) =
                find_protocol_qualified_by_span(&ast.items, "", raw_name, span)
            {
                return by_span;
            }
        }
    }
    raw_name.to_string()
}

#[derive(Default)]
pub(crate) struct ProtoFlowFacts {
    pub(crate) var_defs: BTreeMap<String, Vec<Expr>>,
    pub(crate) sent_exprs: Vec<Spanned<Expr>>,
    pub(crate) guard_exprs: Vec<Expr>,
    pub(crate) all_exprs: Vec<Expr>,
    pub(crate) all_stmts: Vec<Stmt>,
}

impl ProtoFlowFacts {
    pub(crate) fn collect_proto(&mut self, stmts: &[Spanned<ProtoStmt>]) {
        for item in stmts {
            match &item.node {
                ProtoStmt::State(fields) => {
                    for (name, e) in fields {
                        self.var_defs
                            .entry(name.clone())
                            .or_default()
                            .push(e.node.clone());
                        self.all_exprs.push(e.node.clone());
                    }
                }
                ProtoStmt::ManualRound { body, .. }
                | ProtoStmt::LoopRound { body, .. }
                | ProtoStmt::Phase { body, .. } => self.collect_proto(body),
                ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                    for s in body {
                        self.collect_stmt(&s.node);
                    }
                }
                ProtoStmt::SendArrow { msg, .. } => {
                    self.sent_exprs.push(msg.clone());
                    self.all_exprs.push(msg.node.clone());
                }
                ProtoStmt::Stmt(s) => self.collect_stmt(s),
            }
        }
    }

    pub(crate) fn collect_stmt(&mut self, stmt: &Stmt) {
        self.all_stmts.push(stmt.clone());
        match stmt {
            Stmt::Assign { pattern, value, .. } => {
                let mut names = Vec::new();
                collect_pattern_names(pattern, &mut names);
                for name in names {
                    self.var_defs
                        .entry(name)
                        .or_default()
                        .push(value.node.clone());
                }
                self.all_exprs.push(value.node.clone());
            }
            Stmt::Sample { dist, .. } => self.all_exprs.push(dist.node.clone()),
            Stmt::Recv { source, .. } => self.all_exprs.push(source.node.clone()),
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                self.guard_exprs.push(cond.node.clone());
                self.all_exprs.push(cond.node.clone());
            }
            Stmt::Print(xs) | Stmt::Log(xs) => {
                for e in xs {
                    self.all_exprs.push(e.node.clone());
                }
            }
            Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
                self.sent_exprs.push(e.clone());
                self.all_exprs.push(e.node.clone());
            }
            Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
                self.sent_exprs.push(msg.clone());
                self.all_exprs.push(msg.node.clone());
            }
            Stmt::Leak(args) | Stmt::Plot { args } => {
                for a in args {
                    self.all_exprs.push(a.value.node.clone());
                }
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                self.sent_exprs.push(e.clone());
                self.all_exprs.push(e.node.clone());
            }
            Stmt::For { iter, body, .. } => {
                self.all_exprs.push(iter.node.clone());
                for s in body {
                    self.collect_stmt(&s.node);
                }
            }
            Stmt::While { cond, body, .. } => {
                self.all_exprs.push(cond.node.clone());
                for s in body {
                    self.collect_stmt(&s.node);
                }
            }
            Stmt::Loop { body } => {
                for s in body {
                    self.collect_stmt(&s.node);
                }
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.all_exprs.push(cond.node.clone());
                for s in then_branch {
                    self.collect_stmt(&s.node);
                }
                if let Some(eb) = else_branch {
                    for s in eb {
                        self.collect_stmt(&s.node);
                    }
                }
            }
            Stmt::Match { scrutinee, arms } => {
                self.all_exprs.push(scrutinee.node.clone());
                for (_, body) in arms {
                    for s in body {
                        self.collect_stmt(&s.node);
                    }
                }
            }
            _ => {}
        }
    }

    pub(crate) fn sent_var_closure(&self) -> BTreeSet<String> {
        let mut sent_vars = BTreeSet::new();
        for e in &self.sent_exprs {
            collect_expr_idents_bake(&e.node, &mut sent_vars);
        }
        let mut changed = true;
        while changed {
            changed = false;
            let snapshot: Vec<String> = sent_vars.iter().cloned().collect();
            for v in snapshot {
                if let Some(defs) = self.var_defs.get(&v) {
                    for def in defs {
                        let mut ids = BTreeSet::new();
                        collect_expr_idents_bake(def, &mut ids);
                        for id in ids {
                            if sent_vars.insert(id) {
                                changed = true;
                            }
                        }
                    }
                }
            }
        }
        sent_vars
    }
}
