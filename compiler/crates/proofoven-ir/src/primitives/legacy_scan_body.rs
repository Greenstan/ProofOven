use proofoven_syntax::*;

use super::legacy_attr::{CLASSICAL_NAMESPACE_INFO, LEGACY_NAMESPACE_INFO};
use super::legacy_scan::ScanCtx;
use super::lookup::lookup_weak_or_broken_primitive;

fn expr_dotted_segments(expr: &Expr) -> Option<Vec<String>> {
    match expr {
        Expr::Ident(s) => Some(vec![s.clone()]),
        Expr::Field { base, field } => {
            let mut parts = expr_dotted_segments(&base.node)?;
            parts.push(field.clone());
            Some(parts)
        }
        _ => None,
    }
}

fn static_string_index(expr: &Expr) -> Option<&str> {
    match expr {
        Expr::Str(s) => Some(s.as_str()),
        _ => None,
    }
}

impl<'a> ScanCtx<'a> {
    pub(super) fn scan_headers(
        &mut self,
        headers: &TheoremHeaders,
        ctx: &str,
        proto_name: Option<&str>,
        allowed: bool,
    ) {
        for r in &headers.requires {
            self.scan_expr(&r.node, r.span, ctx, proto_name, allowed);
        }
        for a in &headers.assuming {
            self.scan_expr(&a.node, a.span, ctx, proto_name, allowed);
        }
        if let Some(c) = &headers.claim {
            self.scan_expr(&c.node, c.span, ctx, proto_name, allowed);
        }
        if let Some(b) = &headers.bound {
            self.scan_expr(&b.node, b.span, ctx, proto_name, allowed);
        }
    }

    pub(super) fn scan_proof(
        &mut self,
        proof: &[Spanned<ProofItem>],
        ctx: &str,
        proto_name: Option<&str>,
        allowed: bool,
    ) {
        for item in proof {
            match &item.node {
                ProofItem::Case { body, .. } => self.scan_proof(body, ctx, proto_name, allowed),
                ProofItem::Game { patches, body, .. } => {
                    for p in patches {
                        match &p.node {
                            GamePatch::Replace { target, replacement } => {
                                self.scan_expr(&target.node, target.span, ctx, proto_name, allowed);
                                self.scan_expr(&replacement.node, replacement.span, ctx, proto_name, allowed);
                            }
                            GamePatch::OnHandler { body, .. } => {
                                self.scan_stmts(body, ctx, proto_name, allowed);
                            }
                            GamePatch::Stmt(s) => self.scan_stmt(s, p.span, ctx, proto_name, allowed),
                        }
                    }
                    self.scan_stmts(body, ctx, proto_name, allowed);
                }
                ProofItem::Stmt(s) => self.scan_stmt(s, item.span, ctx, proto_name, allowed),
                _ => {}
            }
        }
    }

    pub(super) fn scan_proto_stmts(
        &mut self,
        stmts: &[Spanned<ProtoStmt>],
        ctx: &str,
        proto_name: Option<&str>,
        allowed: bool,
    ) {
        for item in stmts {
            match &item.node {
                ProtoStmt::State(fields) => {
                    for (_, e) in fields {
                        self.scan_expr(&e.node, e.span, ctx, proto_name, allowed);
                    }
                }
                ProtoStmt::ManualRound { body, .. }
                | ProtoStmt::LoopRound { body, .. }
                | ProtoStmt::Phase { body, .. } => {
                    self.scan_proto_stmts(body, ctx, proto_name, allowed);
                }
                ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                    self.scan_stmts(body, ctx, proto_name, allowed);
                }
                ProtoStmt::SendArrow { msg, .. } => {
                    self.scan_expr(&msg.node, msg.span, ctx, proto_name, allowed);
                }
                ProtoStmt::Stmt(s) => self.scan_stmt(s, item.span, ctx, proto_name, allowed),
            }
        }
    }

    pub(super) fn scan_stmts(
        &mut self,
        stmts: &[Spanned<Stmt>],
        ctx: &str,
        proto_name: Option<&str>,
        allowed: bool,
    ) {
        for s in stmts {
            self.scan_stmt(&s.node, s.span, ctx, proto_name, allowed);
        }
    }

    pub(super) fn scan_stmt(
        &mut self,
        stmt: &Stmt,
        _span: Span,
        ctx: &str,
        proto_name: Option<&str>,
        allowed: bool,
    ) {
        match stmt {
            Stmt::Assign { pattern, value, .. } => {
                self.scan_expr(&value.node, value.span, ctx, proto_name, allowed);
                if let Pattern::Ident(name) = pattern {
                    if let Some(segs) = expr_dotted_segments(&value.node) {
                        let resolved = self.canonical_path(&segs);
                        if resolved.first().map(String::as_str) == Some("std") {
                            self.local_ns_aliases.insert(name.clone(), resolved);
                        } else {
                            self.local_ns_aliases.remove(name);
                        }
                    } else {
                        self.local_ns_aliases.remove(name);
                    }
                }
            }
            Stmt::Sample { dist, .. } => self.scan_expr(&dist.node, dist.span, ctx, proto_name, allowed),
            Stmt::Recv { source, .. } => self.scan_expr(&source.node, source.span, ctx, proto_name, allowed),
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                self.scan_expr(&cond.node, cond.span, ctx, proto_name, allowed);
            }
            Stmt::Print(xs) | Stmt::Log(xs) => {
                for x in xs {
                    self.scan_expr(&x.node, x.span, ctx, proto_name, allowed);
                }
            }
            Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
                self.scan_expr(&e.node, e.span, ctx, proto_name, allowed);
            }
            Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
                self.scan_expr(&msg.node, msg.span, ctx, proto_name, allowed);
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                self.scan_expr(&e.node, e.span, ctx, proto_name, allowed);
            }
            Stmt::For { iter, body, .. } => {
                self.scan_expr(&iter.node, iter.span, ctx, proto_name, allowed);
                self.scan_stmts(body, ctx, proto_name, allowed);
            }
            Stmt::While { cond, body, .. } => {
                self.scan_expr(&cond.node, cond.span, ctx, proto_name, allowed);
                self.scan_stmts(body, ctx, proto_name, allowed);
            }
            Stmt::Loop { body } => self.scan_stmts(body, ctx, proto_name, allowed),
            Stmt::If { cond, then_branch, else_branch } => {
                self.scan_expr(&cond.node, cond.span, ctx, proto_name, allowed);
                self.scan_stmts(then_branch, ctx, proto_name, allowed);
                if let Some(eb) = else_branch {
                    self.scan_stmts(eb, ctx, proto_name, allowed);
                }
            }
            Stmt::Match { scrutinee, arms } => {
                self.scan_expr(&scrutinee.node, scrutinee.span, ctx, proto_name, allowed);
                for (_, body) in arms {
                    self.scan_stmts(body, ctx, proto_name, allowed);
                }
            }
            Stmt::Leak(args) | Stmt::Plot { args } => {
                for a in args {
                    self.scan_expr(&a.value.node, a.value.span, ctx, proto_name, allowed);
                }
            }
            Stmt::Time { expr, iters, .. } => {
                self.scan_expr(&expr.node, expr.span, ctx, proto_name, allowed);
                if let Some(it) = iters {
                    self.scan_expr(&it.node, it.span, ctx, proto_name, allowed);
                }
            }
            Stmt::BigO { target, vary } => {
                self.scan_expr(&target.node, target.span, ctx, proto_name, allowed);
                for (_, e) in vary {
                    self.scan_expr(&e.node, e.span, ctx, proto_name, allowed);
                }
            }
            Stmt::StepRound { round } => {
                self.scan_expr(&round.node, round.span, ctx, proto_name, allowed);
            }
            _ => {}
        }
    }

    pub(super) fn scan_expr(
        &mut self,
        expr: &Expr,
        span: Span,
        ctx: &str,
        proto_name: Option<&str>,
        allowed: bool,
    ) {
        match expr {
            Expr::Ident(name) => {
                let raw = [name.clone()];
                let resolved = self.canonical_path(&raw);
                let candidate = resolved
                    .last()
                    .cloned()
                    .unwrap_or_else(|| name.clone());
                if !self.is_shadowed_path(&raw, &resolved) {
                    if let Some(info) = lookup_weak_or_broken_primitive(&candidate) {
                        self.record_usage(info, span, ctx.to_string(), proto_name, false, allowed);
                    }
                }
            }
            Expr::Field { base, field } => {
                let raw_opt = expr_dotted_segments(expr);
                let resolved_opt = raw_opt.as_ref().map(|segs| self.canonical_path(segs));
                let target_name = resolved_opt
                    .as_ref()
                    .and_then(|p| p.last().cloned())
                    .unwrap_or_else(|| field.clone());
                let shadowed = match (&raw_opt, &resolved_opt) {
                    (Some(raw), Some(res)) => self.is_shadowed_path(raw, res),
                    _ => self.is_shadowed_path(std::slice::from_ref(field), std::slice::from_ref(&target_name)),
                };
                if !shadowed {
                    if let Some(info) = lookup_weak_or_broken_primitive(&target_name) {
                        self.record_usage(info, span, ctx.to_string(), proto_name, false, allowed);
                    }
                }
                self.scan_expr(&base.node, base.span, ctx, proto_name, allowed);
            }
            Expr::Call { callee, using, args } => {
                self.scan_expr(&callee.node, callee.span, ctx, proto_name, allowed);
                for (_, e) in using {
                    self.scan_expr(&e.node, e.span, ctx, proto_name, allowed);
                }
                for a in args {
                    self.scan_expr(&a.value.node, a.value.span, ctx, proto_name, allowed);
                }
            }
            Expr::Unary { expr, .. }
            | Expr::InlineSample(expr)
            | Expr::Card(expr)
            | Expr::Prob(expr) => {
                self.scan_expr(&expr.node, expr.span, ctx, proto_name, allowed);
            }
            Expr::Binary { lhs, rhs, .. } => {
                self.scan_expr(&lhs.node, lhs.span, ctx, proto_name, allowed);
                self.scan_expr(&rhs.node, rhs.span, ctx, proto_name, allowed);
            }
            Expr::Index { base, index } => {
                if let Some(base_segs) = expr_dotted_segments(&base.node) {
                    let canonical_base = self.std_namespace_path(&base_segs);
                    if canonical_base.first().map(String::as_str) == Some("std") {
                        if let Some(key) = static_string_index(&index.node) {
                            let full = format!("{}.{}", canonical_base.join("."), key);
                            if let Some(info) = lookup_weak_or_broken_primitive(&full) {
                                self.record_usage(
                                    info,
                                    span,
                                    format!("{ctx} via indexed `{full}`"),
                                    proto_name,
                                    false,
                                    allowed,
                                );
                            }
                        } else if canonical_base.len() >= 2
                            && canonical_base[0] == "std"
                            && matches!(canonical_base[1].as_str(), "legacy" | "classical")
                        {
                            // Dynamic key into a broken stdlib namespace is rejected fail-closed.
                            let ns = canonical_base.join(".");
                            let info = if canonical_base[1] == "classical" {
                                &CLASSICAL_NAMESPACE_INFO
                            } else {
                                &LEGACY_NAMESPACE_INFO
                            };
                            self.record_usage(
                                info,
                                index.span,
                                format!("dynamic non-static key indexing `{ns}` in {ctx}"),
                                proto_name,
                                false,
                                allowed,
                            );
                        }
                    }
                }
                self.scan_expr(&base.node, base.span, ctx, proto_name, allowed);
                self.scan_expr(&index.node, index.span, ctx, proto_name, allowed);
            }
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
                for x in xs {
                    self.scan_expr(&x.node, x.span, ctx, proto_name, allowed);
                }
            }
            Expr::Map(pairs) => {
                for (k, v) in pairs {
                    self.scan_expr(&k.node, k.span, ctx, proto_name, allowed);
                    self.scan_expr(&v.node, v.span, ctx, proto_name, allowed);
                }
            }
            Expr::ListComp { elem, iter, filter, .. }
            | Expr::SetComp { elem, iter, filter, .. } => {
                self.scan_expr(&elem.node, elem.span, ctx, proto_name, allowed);
                self.scan_expr(&iter.node, iter.span, ctx, proto_name, allowed);
                if let Some(f) = filter {
                    self.scan_expr(&f.node, f.span, ctx, proto_name, allowed);
                }
            }
            Expr::Lambda { body: LambdaBody::Expr(e), .. } => {
                self.scan_expr(&e.node, e.span, ctx, proto_name, allowed);
            }
            Expr::Lambda { body: LambdaBody::Block(stmts), .. } => {
                self.scan_stmts(stmts, ctx, proto_name, allowed);
            }
            Expr::IfExpr { cond, then_expr, else_expr } => {
                self.scan_expr(&cond.node, cond.span, ctx, proto_name, allowed);
                self.scan_expr(&then_expr.node, then_expr.span, ctx, proto_name, allowed);
                self.scan_expr(&else_expr.node, else_expr.span, ctx, proto_name, allowed);
            }
            Expr::Realizes { proto, func } => {
                self.scan_expr(&proto.node, proto.span, ctx, proto_name, allowed);
                self.scan_expr(&func.node, func.span, ctx, proto_name, allowed);
            }
            Expr::Indiff {
                construction,
                ideal,
                simulator,
            } => {
                self.scan_expr(&construction.node, construction.span, ctx, proto_name, allowed);
                self.scan_expr(&ideal.node, ideal.span, ctx, proto_name, allowed);
                if let Some(sim) = simulator {
                    self.scan_expr(&sim.node, sim.span, ctx, proto_name, allowed);
                }
            }
            _ => {}
        }
    }
}
