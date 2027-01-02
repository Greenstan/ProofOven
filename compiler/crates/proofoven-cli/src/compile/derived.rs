pub(super) fn collect_derived_source(ast: &proofoven_syntax::SourceFile) -> Vec<(String, String, String)> {
    use proofoven_ir::invert::{context_from_source_file, derive_inverse, format_fn_decl, FnDecl};
    use proofoven_syntax::{Expr, GamePatch, LambdaBody, ProtoStmt, Spanned, Stmt, TopDecl, UnaryOp};
    use std::collections::{BTreeMap, BTreeSet};

    let ctx = context_from_source_file(ast);
    let schemes = proofoven_ir::schemes::analyze_all_schemes(ast);
    let mut out: Vec<(String, String, String)> = Vec::new();
    let mut seen: BTreeSet<(String, String)> = BTreeSet::new();

    fn find_scheme_info<'a>(
        schemes: &'a [proofoven_ir::schemes::SchemeInfo],
        qname: &str,
    ) -> Option<&'a proofoven_ir::schemes::SchemeInfo> {
        schemes.iter().find(|s| s.qualified_name == qname)
    }

    fn wrt_for_role(
        info: Option<&proofoven_ir::schemes::SchemeInfo>,
        role: Option<&str>,
        f: &FnDecl,
    ) -> String {
        if let Some(info) = info {
            if let Some(roles) = info.roles.as_ref() {
                let name = match role {
                    Some("encrypt") | Some("encode") => roles.msg.as_deref(),
                    Some("decrypt") | Some("decode") => roles.ct.first().map(String::as_str),
                    _ => None,
                };
                if let Some(n) = name {
                    if f.params.iter().any(|p| p.name == n) {
                        return n.to_string();
                    }
                }
            }
        }
        if f.params.is_empty() {
            return String::new();
        }
        // Spec §7.1: default `wrt` outside schemes is the first parameter.
        f.params[0].name.clone()
    }

    fn role_of_method(name: &str) -> Option<&'static str> {
        match name {
            "encrypt" | "enc" => Some("encrypt"),
            "decrypt" | "dec" => Some("decrypt"),
            "encode" => Some("encode"),
            "decode" => Some("decode"),
            _ => None,
        }
    }

    fn walk_expr(
        expr: &Spanned<Expr>,
        ctx: &proofoven_ir::invert::DeriveContext,
        schemes: &[proofoven_ir::schemes::SchemeInfo],
        sibling_fns: &BTreeMap<String, FnDecl>,
        current_scheme: Option<(&str, Option<&str>)>,
        out: &mut Vec<(String, String, String)>,
        seen: &mut BTreeSet<(String, String)>,
    ) {
        match &expr.node {
            Expr::Unary { op: UnaryOp::Inv, expr: inner } => {
                if let Expr::Ident(name) = &inner.node {
                    let (decl_opt, role) = if let Some(d) = sibling_fns.get(name) {
                        (Some(d.clone()), role_of_method(name))
                    } else {
                        (ctx.functions.get(name).cloned(), None)
                    };
                    if let Some(decl) = decl_opt {
                        let info = current_scheme.and_then(|(n, _)| find_scheme_info(schemes, n));
                        let role = role.or(if sibling_fns.contains_key(name) { None } else { None });
                        let wrt = wrt_for_role(info, role, &decl);
                        if !wrt.is_empty() && seen.insert((decl.name.clone(), wrt.clone())) {
                            if let Ok(d) = derive_inverse(&decl, &wrt, ctx) {
                                let src = format_fn_decl(&d);
                                out.push((decl.name.clone(), wrt, src));
                            }
                        }
                    }
                }
            }
            Expr::Call { callee, args, .. } => {
                if let Expr::Ident(cname) = &callee.node {
                    if cname == "inv" && !args.is_empty() {
                        if let Expr::Ident(fname) = &args[0].value.node {
                            let decl_opt = sibling_fns
                                .get(fname)
                                .cloned()
                                .or_else(|| ctx.functions.get(fname).cloned());
                            if let Some(decl) = decl_opt {
                                let mut wrt = String::new();
                                for (i, a) in args.iter().enumerate() {
                                    if a.name.as_deref() == Some("wrt") {
                                        if let Expr::Str(s) = &a.value.node {
                                            wrt = s.clone();
                                        }
                                    } else if i == 1 {
                                        if let Expr::Str(s) = &a.value.node {
                                            wrt = s.clone();
                                        }
                                    }
                                }
                                if wrt.is_empty() {
                                    let info = current_scheme
                                        .and_then(|(n, _)| find_scheme_info(schemes, n));
                                    wrt = wrt_for_role(info, role_of_method(fname), &decl);
                                }
                                if !wrt.is_empty() && seen.insert((decl.name.clone(), wrt.clone())) {
                                    if let Ok(d) = derive_inverse(&decl, &wrt, ctx) {
                                        let src = format_fn_decl(&d);
                                        out.push((decl.name.clone(), wrt, src));
                                    }
                                }
                            }
                        }
                    }
                }
                walk_expr(callee, ctx, schemes, sibling_fns, current_scheme, out, seen);
                for a in args {
                    walk_expr(&a.value, ctx, schemes, sibling_fns, current_scheme, out, seen);
                }
            }
            Expr::Binary { lhs, rhs, .. } => {
                walk_expr(lhs, ctx, schemes, sibling_fns, current_scheme, out, seen);
                walk_expr(rhs, ctx, schemes, sibling_fns, current_scheme, out, seen);
            }
            Expr::Unary { expr: e, .. } => {
                walk_expr(e, ctx, schemes, sibling_fns, current_scheme, out, seen)
            }
            Expr::Field { base, .. } => {
                walk_expr(base, ctx, schemes, sibling_fns, current_scheme, out, seen)
            }
            Expr::Index { base, index } => {
                walk_expr(base, ctx, schemes, sibling_fns, current_scheme, out, seen);
                walk_expr(index, ctx, schemes, sibling_fns, current_scheme, out, seen);
            }
            Expr::Slice {
                base, start, end, ..
            } => {
                walk_expr(base, ctx, schemes, sibling_fns, current_scheme, out, seen);
                if let Some(s) = start {
                    walk_expr(s, ctx, schemes, sibling_fns, current_scheme, out, seen);
                }
                if let Some(e) = end {
                    walk_expr(e, ctx, schemes, sibling_fns, current_scheme, out, seen);
                }
            }
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
                for x in xs {
                    walk_expr(x, ctx, schemes, sibling_fns, current_scheme, out, seen);
                }
            }
            Expr::Map(entries) => {
                for (k, v) in entries {
                    walk_expr(k, ctx, schemes, sibling_fns, current_scheme, out, seen);
                    walk_expr(v, ctx, schemes, sibling_fns, current_scheme, out, seen);
                }
            }
            Expr::Range { start, end, .. } => {
                walk_expr(start, ctx, schemes, sibling_fns, current_scheme, out, seen);
                walk_expr(end, ctx, schemes, sibling_fns, current_scheme, out, seen);
            }
            Expr::ListComp { elem, iter, filter, .. }
            | Expr::SetComp { elem, iter, filter, .. } => {
                walk_expr(elem, ctx, schemes, sibling_fns, current_scheme, out, seen);
                walk_expr(iter, ctx, schemes, sibling_fns, current_scheme, out, seen);
                if let Some(f) = filter {
                    walk_expr(f, ctx, schemes, sibling_fns, current_scheme, out, seen);
                }
            }
            Expr::Lambda { params, body } => {
                for p in params {
                    if let Some(def) = &p.default {
                        walk_expr(def, ctx, schemes, sibling_fns, current_scheme, out, seen);
                    }
                }
                match body {
                    LambdaBody::Expr(e) => {
                        walk_expr(e, ctx, schemes, sibling_fns, current_scheme, out, seen);
                    }
                    LambdaBody::Block(stmts) => {
                        walk_stmts(stmts, ctx, schemes, sibling_fns, current_scheme, out, seen);
                    }
                }
            }
            Expr::InlineSample(e) | Expr::Card(e) | Expr::Prob(e) => {
                walk_expr(e, ctx, schemes, sibling_fns, current_scheme, out, seen);
            }
            Expr::Realizes { proto, func } => {
                walk_expr(proto, ctx, schemes, sibling_fns, current_scheme, out, seen);
                walk_expr(func, ctx, schemes, sibling_fns, current_scheme, out, seen);
            }
            Expr::Indiff {
                construction,
                ideal,
                simulator,
            } => {
                walk_expr(construction, ctx, schemes, sibling_fns, current_scheme, out, seen);
                walk_expr(ideal, ctx, schemes, sibling_fns, current_scheme, out, seen);
                if let Some(sim) = simulator {
                    walk_expr(sim, ctx, schemes, sibling_fns, current_scheme, out, seen);
                }
            }
            Expr::IfExpr { cond, then_expr, else_expr } => {
                walk_expr(cond, ctx, schemes, sibling_fns, current_scheme, out, seen);
                walk_expr(then_expr, ctx, schemes, sibling_fns, current_scheme, out, seen);
                walk_expr(else_expr, ctx, schemes, sibling_fns, current_scheme, out, seen);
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

    fn walk_stmts(
        stmts: &[Spanned<Stmt>],
        ctx: &proofoven_ir::invert::DeriveContext,
        schemes: &[proofoven_ir::schemes::SchemeInfo],
        sibling_fns: &BTreeMap<String, FnDecl>,
        current_scheme: Option<(&str, Option<&str>)>,
        out: &mut Vec<(String, String, String)>,
        seen: &mut BTreeSet<(String, String)>,
    ) {
        for st in stmts {
            match &st.node {
                Stmt::Assign { value, .. } => {
                    walk_expr(value, ctx, schemes, sibling_fns, current_scheme, out, seen)
                }
                Stmt::Sample { dist, .. } => {
                    walk_expr(dist, ctx, schemes, sibling_fns, current_scheme, out, seen)
                }
                Stmt::Recv { source, .. } => {
                    walk_expr(source, ctx, schemes, sibling_fns, current_scheme, out, seen)
                }
                Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
                    walk_expr(e, ctx, schemes, sibling_fns, current_scheme, out, seen)
                }
                Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
                    walk_expr(msg, ctx, schemes, sibling_fns, current_scheme, out, seen)
                }
                Stmt::Leak(args) | Stmt::Plot { args } => {
                    for a in args {
                        walk_expr(&a.value, ctx, schemes, sibling_fns, current_scheme, out, seen);
                    }
                }
                Stmt::Print(args) | Stmt::Log(args) => {
                    for a in args {
                        walk_expr(a, ctx, schemes, sibling_fns, current_scheme, out, seen);
                    }
                }
                Stmt::Return(opt) | Stmt::Break(opt) => {
                    if let Some(e) = opt {
                        walk_expr(e, ctx, schemes, sibling_fns, current_scheme, out, seen);
                    }
                }
                Stmt::Abort(_) | Stmt::Continue => {}
                Stmt::For { iter, body, .. } => {
                    walk_expr(iter, ctx, schemes, sibling_fns, current_scheme, out, seen);
                    walk_stmts(body, ctx, schemes, sibling_fns, current_scheme, out, seen);
                }
                Stmt::While {
                    cond,
                    expected_iters,
                    body,
                } => {
                    walk_expr(cond, ctx, schemes, sibling_fns, current_scheme, out, seen);
                    if let Some(n) = expected_iters {
                        walk_expr(n, ctx, schemes, sibling_fns, current_scheme, out, seen);
                    }
                    walk_stmts(body, ctx, schemes, sibling_fns, current_scheme, out, seen);
                }
                Stmt::Loop { body } => {
                    walk_stmts(body, ctx, schemes, sibling_fns, current_scheme, out, seen);
                }
                Stmt::If { cond, then_branch, else_branch } => {
                    walk_expr(cond, ctx, schemes, sibling_fns, current_scheme, out, seen);
                    walk_stmts(then_branch, ctx, schemes, sibling_fns, current_scheme, out, seen);
                    if let Some(eb) = else_branch {
                        walk_stmts(eb, ctx, schemes, sibling_fns, current_scheme, out, seen);
                    }
                }
                Stmt::Match { scrutinee, arms } => {
                    walk_expr(scrutinee, ctx, schemes, sibling_fns, current_scheme, out, seen);
                    for (_, arm_body) in arms {
                        walk_stmts(arm_body, ctx, schemes, sibling_fns, current_scheme, out, seen);
                    }
                }
                Stmt::StepRound { round } => {
                    walk_expr(round, ctx, schemes, sibling_fns, current_scheme, out, seen);
                }
                Stmt::Time { expr, iters, .. } => {
                    walk_expr(expr, ctx, schemes, sibling_fns, current_scheme, out, seen);
                    if let Some(n) = iters {
                        walk_expr(n, ctx, schemes, sibling_fns, current_scheme, out, seen);
                    }
                }
                Stmt::BigO { target, vary } => {
                    walk_expr(target, ctx, schemes, sibling_fns, current_scheme, out, seen);
                    for (_, v) in vary {
                        walk_expr(v, ctx, schemes, sibling_fns, current_scheme, out, seen);
                    }
                }
                Stmt::Assert { cond, .. } | Stmt::Verify { cond, .. } => {
                    walk_expr(cond, ctx, schemes, sibling_fns, current_scheme, out, seen)
                }
            }
        }
    }

    fn walk_proto_stmts(
        pstmts: &[Spanned<ProtoStmt>],
        ctx: &proofoven_ir::invert::DeriveContext,
        schemes: &[proofoven_ir::schemes::SchemeInfo],
        sibling_fns: &BTreeMap<String, FnDecl>,
        current_scheme: Option<(&str, Option<&str>)>,
        out: &mut Vec<(String, String, String)>,
        seen: &mut BTreeSet<(String, String)>,
    ) {
        for ps in pstmts {
            match &ps.node {
                ProtoStmt::State(binds) => {
                    for (_, e) in binds {
                        walk_expr(e, ctx, schemes, sibling_fns, current_scheme, out, seen);
                    }
                }
                ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                    walk_proto_stmts(body, ctx, schemes, sibling_fns, current_scheme, out, seen);
                }
                ProtoStmt::LoopRound { range, body, .. } => {
                    walk_expr(range, ctx, schemes, sibling_fns, current_scheme, out, seen);
                    walk_proto_stmts(body, ctx, schemes, sibling_fns, current_scheme, out, seen);
                }
                ProtoStmt::PartyBlock { body, .. } => {
                    walk_stmts(body, ctx, schemes, sibling_fns, current_scheme, out, seen);
                }
                ProtoStmt::SendArrow { msg, .. } => {
                    walk_expr(msg, ctx, schemes, sibling_fns, current_scheme, out, seen);
                }
                ProtoStmt::OnHandler {
                    args, guard, body, ..
                } => {
                    for a in args {
                        walk_expr(a, ctx, schemes, sibling_fns, current_scheme, out, seen);
                    }
                    if let Some(g) = guard {
                        walk_expr(g, ctx, schemes, sibling_fns, current_scheme, out, seen);
                    }
                    walk_stmts(body, ctx, schemes, sibling_fns, current_scheme, out, seen);
                }
                ProtoStmt::Stmt(st) => {
                    let single = vec![proofoven_syntax::Spanned::new(st.clone(), ps.span)];
                    walk_stmts(&single, ctx, schemes, sibling_fns, current_scheme, out, seen);
                }
            }
        }
    }

    fn walk_decls(
        items: &[Spanned<TopDecl>],
        prefix: &mut Vec<String>,
        ctx: &proofoven_ir::invert::DeriveContext,
        schemes: &[proofoven_ir::schemes::SchemeInfo],
        out: &mut Vec<(String, String, String)>,
        seen: &mut BTreeSet<(String, String)>,
    ) {
        for item in items {
            match &item.node {
                TopDecl::Scheme { name, body, .. } => {
                    prefix.push(name.clone());
                    let qname = prefix.join(".");
                    let info = find_scheme_info(schemes, &qname);
                    let mut sibling_fns: BTreeMap<String, FnDecl> = BTreeMap::new();
                    for m in body {
                        if let TopDecl::Fn { attrs, name: mn, params, ret, body: mb, .. } = &m.node {
                            sibling_fns.insert(
                                mn.clone(),
                                FnDecl::from_top_decl(mn, attrs, params, ret.as_ref(), mb),
                            );
                        }
                    }
                    for m in body {
                        match &m.node {
                            TopDecl::SchemeAlias { name: alias, value, .. } => {
                                if let Expr::Unary { op: UnaryOp::Inv, expr: inner } = &value.node {
                                    if let Expr::Ident(tname) = &inner.node {
                                        if let Some(decl) = sibling_fns.get(tname).cloned() {
                                            let scheme_role = role_of_method(alias);
                                            let target_role = match scheme_role {
                                                Some("decrypt") => Some("encrypt"),
                                                Some("decode") => Some("encode"),
                                                Some("encrypt") => Some("decrypt"),
                                                Some("encode") => Some("decode"),
                                                _ => role_of_method(tname),
                                            };
                                            let wrt = wrt_for_role(info, target_role, &decl);
                                            if !wrt.is_empty()
                                                && seen.insert((format!("{qname}.{tname}"), wrt.clone()))
                                            {
                                                if let Ok(mut d) = derive_inverse(&decl, &wrt, ctx) {
                                                    d.name = alias.clone();
                                                    let src = format_fn_decl(&d);
                                                    out.push((format!("{qname}.{alias}"), wrt, src));
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            TopDecl::Fn { attrs, name: mn, params, ret, body: mb, .. } => {
                                let decl = FnDecl::from_top_decl(mn, attrs, params, ret.as_ref(), mb);
                                let info_scheme = (qname.as_str(), Some(mn.as_str()));
                                let stmts = &decl.body;
                                walk_stmts(
                                    stmts,
                                    ctx,
                                    schemes,
                                    &sibling_fns,
                                    Some(info_scheme),
                                    out,
                                    seen,
                                );
                            }
                            _ => {}
                        }
                    }
                    prefix.pop();
                }
                TopDecl::Module { name, body, .. } | TopDecl::Algebra { name, body, .. } => {
                    prefix.push(name.clone());
                    walk_decls(body, prefix, ctx, schemes, out, seen);
                    prefix.pop();
                }
                TopDecl::Fn { attrs, name, params, ret, body, .. } => {
                    let decl = FnDecl::from_top_decl(name, attrs, params, ret.as_ref(), body);
                    let stmts = &decl.body;
                    walk_stmts(stmts, ctx, schemes, &BTreeMap::new(), None, out, seen);
                }
                TopDecl::Protocol { body, .. } | TopDecl::Functionality { body, .. } => {
                    walk_proto_stmts(body, ctx, schemes, &BTreeMap::new(), None, out, seen);
                }
                TopDecl::Game { patches, body, .. } => {
                    for patch in patches {
                        match &patch.node {
                            GamePatch::Replace {
                                target,
                                replacement,
                            } => {
                                walk_expr(target, ctx, schemes, &BTreeMap::new(), None, out, seen);
                                walk_expr(
                                    replacement,
                                    ctx,
                                    schemes,
                                    &BTreeMap::new(),
                                    None,
                                    out,
                                    seen,
                                );
                            }
                            GamePatch::OnHandler {
                                args, guard, body, ..
                            } => {
                                for a in args {
                                    walk_expr(a, ctx, schemes, &BTreeMap::new(), None, out, seen);
                                }
                                if let Some(g) = guard {
                                    walk_expr(g, ctx, schemes, &BTreeMap::new(), None, out, seen);
                                }
                                walk_stmts(body, ctx, schemes, &BTreeMap::new(), None, out, seen);
                            }
                            GamePatch::Stmt(st) => {
                                let single =
                                    vec![proofoven_syntax::Spanned::new(st.clone(), patch.span)];
                                walk_stmts(
                                    &single,
                                    ctx,
                                    schemes,
                                    &BTreeMap::new(),
                                    None,
                                    out,
                                    seen,
                                );
                            }
                        }
                    }
                    walk_stmts(body, ctx, schemes, &BTreeMap::new(), None, out, seen);
                }
                TopDecl::Const { value, .. } => {
                    walk_expr(value, ctx, schemes, &BTreeMap::new(), None, out, seen);
                }
                TopDecl::SBox {
                    where_binds,
                    table,
                    body,
                    ..
                } => {
                    for (_, e) in where_binds {
                        walk_expr(e, ctx, schemes, &BTreeMap::new(), None, out, seen);
                    }
                    if let Some(tbl) = table {
                        for e in tbl {
                            walk_expr(e, ctx, schemes, &BTreeMap::new(), None, out, seen);
                        }
                    }
                    walk_stmts(body, ctx, schemes, &BTreeMap::new(), None, out, seen);
                }
                TopDecl::Assumption { body, games, .. } => {
                    walk_stmts(body, ctx, schemes, &BTreeMap::new(), None, out, seen);
                    walk_decls(games, prefix, ctx, schemes, out, seen);
                }
                TopDecl::Reduction { body, methods, .. } => {
                    walk_stmts(body, ctx, schemes, &BTreeMap::new(), None, out, seen);
                    walk_decls(methods, prefix, ctx, schemes, out, seen);
                }
                TopDecl::ZkTx { state, requires, .. } => {
                    for (_, e) in state {
                        walk_expr(e, ctx, schemes, &BTreeMap::new(), None, out, seen);
                    }
                    walk_stmts(requires, ctx, schemes, &BTreeMap::new(), None, out, seen);
                }
                TopDecl::Scenario { steps, expects, .. } => {
                    walk_stmts(steps, ctx, schemes, &BTreeMap::new(), None, out, seen);
                    for e in expects {
                        walk_expr(e, ctx, schemes, &BTreeMap::new(), None, out, seen);
                    }
                }
                TopDecl::Simulator { body, .. }
                | TopDecl::Oracle { body, .. }
                | TopDecl::Stub { body, .. }
                | TopDecl::Detector { body, .. }
                | TopDecl::AttackModel { body, .. }
                | TopDecl::Refine { body, .. }
                | TopDecl::Test { body, .. }
                | TopDecl::Property { body, .. }
                | TopDecl::Bench { body, .. } => {
                    walk_stmts(body, ctx, schemes, &BTreeMap::new(), None, out, seen);
                }
                TopDecl::Theorem { refine, .. } => {
                    walk_stmts(refine, ctx, schemes, &BTreeMap::new(), None, out, seen);
                }
                TopDecl::Stmt(st) => {
                    let single = vec![proofoven_syntax::Spanned::new(st.clone(), item.span)];
                    walk_stmts(&single, ctx, schemes, &BTreeMap::new(), None, out, seen);
                }
                TopDecl::Level(_)
                | TopDecl::Import(_)
                | TopDecl::SecParam { .. }
                | TopDecl::TypeAlias { .. }
                | TopDecl::Struct { .. }
                | TopDecl::Enum { .. }
                | TopDecl::SchemeAlias { .. }
                | TopDecl::Impl { .. }
                | TopDecl::Sketch { .. }
                | TopDecl::Lemma { .. } => {}
            }
        }
    }

    let mut prefix = Vec::new();
    walk_decls(&ast.items, &mut prefix, &ctx, &schemes, &mut out, &mut seen);
    out
}
