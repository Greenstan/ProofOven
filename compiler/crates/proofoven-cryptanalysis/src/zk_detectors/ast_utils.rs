//! Shared AST traversal and canonicalization utilities for ZK and ROS detectors.

use proofoven_syntax::*;
use std::collections::BTreeSet;

pub(crate) fn collect_top_decls(decls: &[Spanned<TopDecl>]) -> Vec<&Spanned<TopDecl>> {
    let mut out = Vec::new();
    for d in decls {
        out.push(d);
        match &d.node {
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => {
                out.extend(collect_top_decls(body));
            }
            TopDecl::Assumption { games, .. } => {
                out.extend(collect_top_decls(games));
            }
            _ => {}
        }
    }
    out
}

pub(super) fn collect_proto_stmts_as_stmts(body: &[Spanned<ProtoStmt>], out: &mut Vec<Spanned<Stmt>>) {
    for ps in body {
        match &ps.node {
            ProtoStmt::Stmt(s) => out.push(Spanned::new(s.clone(), ps.span)),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                out.extend(body.iter().cloned());
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                collect_proto_stmts_as_stmts(body, out);
            }
            ProtoStmt::State(_) | ProtoStmt::SendArrow { .. } => {}
        }
    }
}

pub(super) fn collect_proto_details<'a>(
    body: &'a [Spanned<ProtoStmt>],
    stmts: &mut Vec<Spanned<Stmt>>,
    send_arrows: &mut Vec<(&'a str, &'a str, &'a Spanned<Expr>)>,
    state_entries: &mut Vec<(&'a str, &'a Spanned<Expr>)>,
    parties: &mut BTreeSet<&'a str>,
) {
    for ps in body {
        match &ps.node {
            ProtoStmt::State(entries) => {
                for (k, v) in entries {
                    state_entries.push((k.as_str(), v));
                }
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                collect_proto_details(body, stmts, send_arrows, state_entries, parties);
            }
            ProtoStmt::PartyBlock { party, body } => {
                parties.insert(party.as_str());
                stmts.extend(body.iter().cloned());
            }
            ProtoStmt::SendArrow { from, to, msg } => {
                parties.insert(from.as_str());
                parties.insert(to.as_str());
                send_arrows.push((from.as_str(), to.as_str(), msg));
            }
            ProtoStmt::OnHandler { body, .. } => {
                stmts.extend(body.iter().cloned());
            }
            ProtoStmt::Stmt(s) => {
                stmts.push(Spanned::new(s.clone(), ps.span));
            }
        }
    }
}

pub(super) fn collect_pattern_names(pat: &Pattern, out: &mut Vec<String>) {
    match pat {
        Pattern::Ident(s) => out.push(s.clone()),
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

pub(super) fn collect_expr_refs(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(s) => {
            out.insert(s.clone());
        }
        Expr::Field { base, field } => {
            if let Expr::Ident(b) = &base.node {
                out.insert(b.clone());
                out.insert(format!("{b}.{field}"));
            } else {
                collect_expr_refs(&base.node, out);
            }
        }
        Expr::Unary { expr: inner, .. }
        | Expr::InlineSample(inner)
        | Expr::Card(inner)
        | Expr::Prob(inner) => {
            collect_expr_refs(&inner.node, out);
        }
        Expr::Binary { lhs, rhs, .. } | Expr::Range { start: lhs, end: rhs, .. } => {
            collect_expr_refs(&lhs.node, out);
            collect_expr_refs(&rhs.node, out);
        }
        Expr::Call {
            callee,
            using,
            args,
        } => {
            collect_expr_refs(&callee.node, out);
            for (_, u) in using {
                collect_expr_refs(&u.node, out);
            }
            for a in args {
                collect_expr_refs(&a.value.node, out);
            }
        }
        Expr::Index { base, index } => {
            collect_expr_refs(&base.node, out);
            collect_expr_refs(&index.node, out);
        }
        Expr::Slice {
            base, start, end, ..
        } => {
            collect_expr_refs(&base.node, out);
            if let Some(s) = start {
                collect_expr_refs(&s.node, out);
            }
            if let Some(e) = end {
                collect_expr_refs(&e.node, out);
            }
        }
        Expr::Tuple(es) | Expr::List(es) | Expr::Set(es) => {
            for e in es {
                collect_expr_refs(&e.node, out);
            }
        }
        Expr::Map(pairs) => {
            for (k, v) in pairs {
                collect_expr_refs(&k.node, out);
                collect_expr_refs(&v.node, out);
            }
        }
        Expr::ListComp {
            elem, iter, filter, ..
        }
        | Expr::SetComp {
            elem, iter, filter, ..
        } => {
            collect_expr_refs(&elem.node, out);
            collect_expr_refs(&iter.node, out);
            if let Some(f) = filter {
                collect_expr_refs(&f.node, out);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_expr_refs(&cond.node, out);
            collect_expr_refs(&then_expr.node, out);
            collect_expr_refs(&else_expr.node, out);
        }
        Expr::Realizes { proto, func } => {
            collect_expr_refs(&proto.node, out);
            collect_expr_refs(&func.node, out);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            collect_expr_refs(&construction.node, out);
            collect_expr_refs(&ideal.node, out);
            if let Some(sim) = simulator {
                collect_expr_refs(&sim.node, out);
            }
        }
        Expr::Lambda { body, .. } => match body {
            LambdaBody::Expr(e) => collect_expr_refs(&e.node, out),
            LambdaBody::Block(_) => {}
        },
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_) => {}
    }
}

pub(super) fn callee_name(expr: &Expr) -> String {
    match expr {
        Expr::Ident(s) => s.clone(),
        Expr::Field { base, field } => format!("{}.{}", callee_name(&base.node), field),
        _ => String::new(),
    }
}

pub(super) fn canonical_expr_key(expr: &Expr) -> String {
    match expr {
        Expr::Int(v) => format!("I({v})"),
        Expr::BigInt(s) => format!("BI({s})"),
        Expr::Float(f) => format!("F({f})"),
        Expr::Bool(b) => format!("B({b})"),
        Expr::Str(s) => format!("S({s})"),
        Expr::Bits { raw, .. } => format!("Bits({raw})"),
        Expr::HexBytes(b) => format!("Hex({b:?})"),
        Expr::Ident(s) => format!("Id({s})"),
        Expr::Unary { op, expr } => format!("U({op:?},{})", canonical_expr_key(&expr.node)),
        Expr::Binary { op, lhs, rhs } => format!(
            "Bin({op:?},{},{})",
            canonical_expr_key(&lhs.node),
            canonical_expr_key(&rhs.node)
        ),
        Expr::Call { callee, args, .. } => {
            let a: Vec<String> = args
                .iter()
                .map(|x| canonical_expr_key(&x.value.node))
                .collect();
            format!("Call({},{})", canonical_expr_key(&callee.node), a.join(","))
        }
        Expr::Field { base, field } => format!("Fld({},{field})", canonical_expr_key(&base.node)),
        Expr::Index { base, index } => format!(
            "Idx({},{})",
            canonical_expr_key(&base.node),
            canonical_expr_key(&index.node)
        ),
        Expr::Tuple(es) => {
            let parts: Vec<String> = es.iter().map(|e| canonical_expr_key(&e.node)).collect();
            format!("Tup({})", parts.join(","))
        }
        Expr::List(es) => {
            let parts: Vec<String> = es.iter().map(|e| canonical_expr_key(&e.node)).collect();
            format!("Lst({})", parts.join(","))
        }
        Expr::Set(es) => {
            let parts: Vec<String> = es.iter().map(|e| canonical_expr_key(&e.node)).collect();
            format!("Set({})", parts.join(","))
        }
        other => format!("{other:?}"),
    }
}
