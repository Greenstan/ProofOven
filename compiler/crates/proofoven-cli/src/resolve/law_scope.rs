use proofoven_syntax::{Expr, LambdaBody, SourceFile, Spanned, Stmt, StubLaw, TopDecl};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone)]
pub(super) struct StubLawContext {
    pub(super) module_path: Vec<String>,
    pub(super) laws: Vec<StubLaw>,
}

pub(super) fn collect_stub_laws(
    items: &[Spanned<TopDecl>],
    module_path: &[String],
    out: &mut BTreeMap<String, StubLawContext>,
) {
    for item in items {
        match &item.node {
            TopDecl::Stub {
                name, constraints, ..
            } => {
                if !constraints.laws.is_empty() {
                    out.insert(
                        name.clone(),
                        StubLawContext {
                            module_path: module_path.to_vec(),
                            laws: constraints.laws.clone(),
                        },
                    );
                }
            }
            TopDecl::Module { name, body, .. } => {
                let mut next_path = module_path.to_vec();
                next_path.push(name.clone());
                collect_stub_laws(body, &next_path, out);
            }
            TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => collect_stub_laws(body, module_path, out),
            _ => {}
        }
    }
}

fn collect_all_stub_names(items: &[Spanned<TopDecl>], out: &mut BTreeSet<String>) {
    for item in items {
        match &item.node {
            TopDecl::Stub { name, .. } => {
                out.insert(name.clone());
            }
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => collect_all_stub_names(body, out),
            _ => {}
        }
    }
}

fn expr_mentions_any(expr: &Expr, names: &BTreeSet<String>) -> bool {
    if names.is_empty() {
        return false;
    }
    match expr {
        Expr::Ident(n) => names.contains(n),
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_) => false,
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => expr_mentions_any(&expr.node, names),
        Expr::Binary { lhs, rhs, .. } => {
            expr_mentions_any(&lhs.node, names) || expr_mentions_any(&rhs.node, names)
        }
        Expr::Call {
            callee,
            using,
            args,
        } => {
            expr_mentions_any(&callee.node, names)
                || using.iter().any(|(_, v)| expr_mentions_any(&v.node, names))
                || args.iter().any(|a| expr_mentions_any(&a.value.node, names))
        }
        Expr::Field { base, .. } => expr_mentions_any(&base.node, names),
        Expr::Index { base, index } => {
            expr_mentions_any(&base.node, names) || expr_mentions_any(&index.node, names)
        }
        Expr::Slice {
            base, start, end, ..
        } => {
            expr_mentions_any(&base.node, names)
                || start
                    .as_ref()
                    .is_some_and(|e| expr_mentions_any(&e.node, names))
                || end
                    .as_ref()
                    .is_some_and(|e| expr_mentions_any(&e.node, names))
        }
        Expr::Range { start, end, .. } => {
            expr_mentions_any(&start.node, names) || expr_mentions_any(&end.node, names)
        }
        Expr::Tuple(items) | Expr::List(items) | Expr::Set(items) => {
            items.iter().any(|e| expr_mentions_any(&e.node, names))
        }
        Expr::Map(entries) => entries
            .iter()
            .any(|(k, v)| expr_mentions_any(&k.node, names) || expr_mentions_any(&v.node, names)),
        Expr::ListComp {
            elem, iter, filter, ..
        }
        | Expr::SetComp {
            elem, iter, filter, ..
        } => {
            expr_mentions_any(&elem.node, names)
                || expr_mentions_any(&iter.node, names)
                || filter
                    .as_ref()
                    .is_some_and(|f| expr_mentions_any(&f.node, names))
        }
        Expr::Lambda { params, body } => {
            params.iter().any(|p| {
                p.default
                    .as_ref()
                    .is_some_and(|d| expr_mentions_any(&d.node, names))
            }) || match body {
                LambdaBody::Expr(e) => expr_mentions_any(&e.node, names),
                LambdaBody::Block(stmts) => stmts.iter().any(|s| stmt_mentions_any(&s.node, names)),
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_mentions_any(&cond.node, names)
                || expr_mentions_any(&then_expr.node, names)
                || expr_mentions_any(&else_expr.node, names)
        }
        Expr::Realizes { proto, func } => {
            expr_mentions_any(&proto.node, names) || expr_mentions_any(&func.node, names)
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            expr_mentions_any(&construction.node, names)
                || expr_mentions_any(&ideal.node, names)
                || simulator
                    .as_ref()
                    .is_some_and(|s| expr_mentions_any(&s.node, names))
        }
    }
}

fn stmt_mentions_any(stmt: &Stmt, names: &BTreeSet<String>) -> bool {
    match stmt {
        Stmt::Assign { value, .. }
        | Stmt::Sample { dist: value, .. }
        | Stmt::Recv { source: value, .. }
        | Stmt::Verify { cond: value, .. }
        | Stmt::Assert { cond: value, .. }
        | Stmt::Output(value)
        | Stmt::Deliver { msg: value, .. }
        | Stmt::Send { msg: value, .. }
        | Stmt::Yield(value)
        | Stmt::StepRound { round: value }
        | Stmt::Expr(value) => expr_mentions_any(&value.node, names),
        Stmt::Return(opt) | Stmt::Break(opt) => opt
            .as_ref()
            .is_some_and(|e| expr_mentions_any(&e.node, names)),
        Stmt::Abort(_) | Stmt::Continue => false,
        Stmt::Print(args) | Stmt::Log(args) => {
            args.iter().any(|e| expr_mentions_any(&e.node, names))
        }
        Stmt::Leak(args) | Stmt::Plot { args } => args
            .iter()
            .any(|a| expr_mentions_any(&a.value.node, names)),
        Stmt::For { iter, body, .. } => {
            expr_mentions_any(&iter.node, names)
                || body.iter().any(|s| stmt_mentions_any(&s.node, names))
        }
        Stmt::While {
            cond,
            expected_iters,
            body,
        } => {
            expr_mentions_any(&cond.node, names)
                || expected_iters
                    .as_ref()
                    .is_some_and(|e| expr_mentions_any(&e.node, names))
                || body.iter().any(|s| stmt_mentions_any(&s.node, names))
        }
        Stmt::Loop { body } => body.iter().any(|s| stmt_mentions_any(&s.node, names)),
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_mentions_any(&cond.node, names)
                || then_branch.iter().any(|s| stmt_mentions_any(&s.node, names))
                || else_branch
                    .as_ref()
                    .is_some_and(|b| b.iter().any(|s| stmt_mentions_any(&s.node, names)))
        }
        Stmt::Match { scrutinee, arms } => {
            expr_mentions_any(&scrutinee.node, names)
                || arms
                    .iter()
                    .any(|(_, b)| b.iter().any(|s| stmt_mentions_any(&s.node, names)))
        }
        Stmt::Time { expr, iters, .. } => {
            expr_mentions_any(&expr.node, names)
                || iters
                    .as_ref()
                    .is_some_and(|e| expr_mentions_any(&e.node, names))
        }
        Stmt::BigO { target, vary } => {
            expr_mentions_any(&target.node, names)
                || vary.iter().any(|(_, v)| expr_mentions_any(&v.node, names))
        }
    }
}

fn filter_decl_for_law_scope(
    item: &Spanned<TopDecl>,
    stub_names: &BTreeSet<String>,
) -> Option<Spanned<TopDecl>> {
    let filtered = match &item.node {
        TopDecl::Level(_)
        | TopDecl::Import(_)
        | TopDecl::SecParam { .. }
        | TopDecl::TypeAlias { .. }
        | TopDecl::Struct { .. }
        | TopDecl::Enum { .. }
        | TopDecl::Algebra { .. }
        | TopDecl::SBox { .. }
        | TopDecl::Scheme { .. }
        | TopDecl::SchemeAlias { .. }
        | TopDecl::Impl { .. }
        | TopDecl::Fn { .. } => item.node.clone(),
        TopDecl::Const { value, .. } if !expr_mentions_any(&value.node, stub_names) => {
            item.node.clone()
        }
        TopDecl::Stmt(Stmt::Assign { value, .. })
            if !expr_mentions_any(&value.node, stub_names) =>
        {
            item.node.clone()
        }
        TopDecl::Module {
            attrs,
            name,
            params,
            body,
        } => {
            let inner: Vec<Spanned<TopDecl>> = body
                .iter()
                .filter_map(|d| filter_decl_for_law_scope(d, stub_names))
                .collect();
            TopDecl::Module {
                attrs: attrs.clone(),
                name: name.clone(),
                params: params.clone(),
                body: inner,
            }
        }
        _ => return None,
    };
    Some(Spanned::new(filtered, item.span))
}

fn collect_enclosing_module_scopes(
    items: &[Spanned<TopDecl>],
    module_path: &[String],
    stub_names: &BTreeSet<String>,
    out: &mut Vec<SourceFile>,
) {
    let Some((head, tail)) = module_path.split_first() else {
        return;
    };
    for item in items {
        if let TopDecl::Module { name, body, .. } = &item.node
            && name == head
        {
            let scope_items: Vec<Spanned<TopDecl>> = body
                .iter()
                .filter_map(|d| filter_decl_for_law_scope(d, stub_names))
                .collect();
            if !scope_items.is_empty() {
                out.push(SourceFile {
                    items: scope_items,
                    source: String::new(),
                });
            }
            collect_enclosing_module_scopes(body, tail, stub_names, out);
            return;
        }
    }
}

/// Build the user-defined declaration AST (functions, constants, imports, modules,
/// types, sboxes, etc.) to load into the behavioral-law evaluation session alongside
/// the candidate primitive preamble. Excludes unresolved stubs and top-level
/// statements referencing them so harness evaluation matches file scope.
pub(super) fn build_law_user_scope(
    ast: &SourceFile,
    module_path: &[String],
) -> (SourceFile, Vec<SourceFile>) {
    let mut stub_names = BTreeSet::new();
    collect_all_stub_names(&ast.items, &mut stub_names);

    let root_items: Vec<Spanned<TopDecl>> = ast
        .items
        .iter()
        .filter_map(|d| filter_decl_for_law_scope(d, &stub_names))
        .collect();
    let user_scope = SourceFile {
        items: root_items,
        source: String::new(),
    };

    let mut enclosing_modules = Vec::new();
    collect_enclosing_module_scopes(&ast.items, module_path, &stub_names, &mut enclosing_modules);
    (user_scope, enclosing_modules)
}
