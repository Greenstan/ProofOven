use proofoven_syntax::*;

use super::ast_helpers::{callee_base_name, format_expr, is_io_expr};
use super::ctx::{EffectKey, LowerCtx};

impl LowerCtx {
    pub(super) fn scan_proof_items(&mut self, items: &[Spanned<ProofItem>]) {
        for item in items {
            match &item.node {
                ProofItem::Case { using, body, .. } => {
                    if let Some(u) = using {
                        self.scan_expr(&u.node);
                    }
                    self.scan_proof_items(body);
                }
                ProofItem::Game { patches, body, .. } => {
                    for p in patches {
                        match &p.node {
                            GamePatch::Replace { target, replacement } => {
                                self.scan_expr(&target.node);
                                self.scan_expr(&replacement.node);
                            }
                            GamePatch::OnHandler { guard, body, .. } => {
                                if let Some(g) = guard {
                                    self.scan_expr(&g.node);
                                }
                                self.scan_stmts(body);
                            }
                            GamePatch::Stmt(s) => self.scan_stmt(s),
                        }
                    }
                    self.scan_stmts(body);
                }
                ProofItem::HopChain { start, hops } => {
                    self.scan_expr(&start.node);
                    for h in hops {
                        self.scan_expr(&h.target.node);
                        if h.strategy.kind == "qrom_o2h" || h.strategy.kind == "quantum_rewind" {
                            self.add_effect(EffectKey::Quantum);
                        }
                        for a in &h.strategy.args {
                            self.scan_expr(&a.node);
                        }
                        if let Some(loss) = &h.loss {
                            self.scan_expr(&loss.node);
                        }
                    }
                }
                ProofItem::ByStrategy(strat) => {
                    if strat.kind == "qrom_o2h" || strat.kind == "quantum_rewind" {
                        self.add_effect(EffectKey::Quantum);
                    }
                    for a in &strat.args {
                        self.scan_expr(&a.node);
                    }
                }
                ProofItem::CheckBound { lhs, rhs } => {
                    self.scan_expr(&lhs.node);
                    self.scan_expr(&rhs.node);
                }
                ProofItem::Stmt(s) => self.scan_stmt(s),
            }
        }
    }

    pub(super) fn scan_proto_stmts(&mut self, stmts: &[Spanned<ProtoStmt>]) {
        for item in stmts {
            match &item.node {
                ProtoStmt::State(fields) => {
                    self.add_effect(EffectKey::State);
                    for (_, e) in fields {
                        self.scan_expr(&e.node);
                    }
                }
                ProtoStmt::ManualRound { body, .. }
                | ProtoStmt::Phase { body, .. } => {
                    self.scan_proto_stmts(body);
                }
                ProtoStmt::LoopRound { range, body, .. } => {
                    self.add_effect(EffectKey::State);
                    self.scan_expr(&range.node);
                    self.scan_proto_stmts(body);
                }
                ProtoStmt::PartyBlock { body, .. } => self.scan_stmts(body),
                ProtoStmt::SendArrow { msg, .. } => {
                    self.add_effect(EffectKey::Network);
                    self.scan_expr(&msg.node);
                }
                ProtoStmt::OnHandler { trigger, args, guard, body } => {
                    if trigger == "cohort" {
                        for a in args.iter().skip(1) {
                            self.scan_expr(&a.node);
                        }
                    } else {
                        self.add_effect(EffectKey::State);
                        if let Some(g) = guard {
                            self.scan_expr(&g.node);
                        }
                        self.scan_stmts(body);
                    }
                }
                ProtoStmt::Stmt(s) => self.scan_stmt(s),
            }
        }
    }

    pub(super) fn scan_stmts(&mut self, stmts: &[Spanned<Stmt>]) {
        for s in stmts {
            self.scan_stmt(&s.node);
        }
    }

    pub(super) fn scan_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Assign { pattern, ty, value } => {
                if matches!(
                    pattern,
                    Pattern::Index { .. } | Pattern::Field { .. } | Pattern::Place { .. }
                ) {
                    self.add_effect(EffectKey::State);
                }
                if let Some(t) = ty {
                    self.scan_type(t);
                }
                self.scan_expr(&value.node);
            }
            Stmt::Sample { dist, .. } => {
                self.add_effect(EffectKey::Prob);
                self.scan_expr(&dist.node);
            }
            Stmt::Recv { source, .. } => {
                self.add_effect(EffectKey::Network);
                let src_text = format_expr(&source.node);
                if src_text.contains("query") {
                    self.add_effect(EffectKey::Oracle(src_text));
                }
                self.scan_expr(&source.node);
            }
            Stmt::Verify { cond, .. } => {
                self.add_effect(EffectKey::Abort);
                self.scan_expr(&cond.node);
            }
            Stmt::Assert { cond, .. } => {
                self.scan_expr(&cond.node);
            }
            Stmt::Print(args) | Stmt::Log(args) => {
                self.add_effect(EffectKey::Trace);
                for a in args {
                    self.scan_expr(&a.node);
                }
            }
            Stmt::Leak(args) => {
                self.add_effect(EffectKey::Trace);
                for a in args {
                    self.scan_expr(&a.value.node);
                }
            }
            Stmt::Time { expr, iters, .. } => {
                self.add_effect(EffectKey::Trace);
                self.scan_expr(&expr.node);
                if let Some(i) = iters {
                    self.scan_expr(&i.node);
                }
            }
            Stmt::BigO { target, vary } => {
                self.add_effect(EffectKey::Trace);
                self.scan_expr(&target.node);
                for (_, e) in vary {
                    self.scan_expr(&e.node);
                }
            }
            Stmt::Plot { args } => {
                self.add_effect(EffectKey::Trace);
                for a in args {
                    self.scan_expr(&a.value.node);
                }
            }
            Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => self.scan_expr(&e.node),
            Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
                self.add_effect(EffectKey::Network);
                self.scan_expr(&msg.node);
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => self.scan_expr(&e.node),
            Stmt::Abort(_) => self.add_effect(EffectKey::Abort),
            Stmt::For { iter, body, .. } => {
                self.scan_expr(&iter.node);
                self.scan_stmts(body);
            }
            Stmt::While { cond, expected_iters, body } => {
                self.add_effect(EffectKey::State);
                self.scan_expr(&cond.node);
                if let Some(e) = expected_iters {
                    self.scan_expr(&e.node);
                }
                self.scan_stmts(body);
            }
            Stmt::Loop { body } => {
                self.add_effect(EffectKey::State);
                self.scan_stmts(body);
            }
            Stmt::If { cond, then_branch, else_branch } => {
                self.scan_expr(&cond.node);
                self.scan_stmts(then_branch);
                if let Some(eb) = else_branch {
                    self.scan_stmts(eb);
                }
            }
            Stmt::Match { scrutinee, arms } => {
                self.scan_expr(&scrutinee.node);
                for (_, body) in arms {
                    self.scan_stmts(body);
                }
            }
            Stmt::StepRound { round } => self.scan_expr(&round.node),
            Stmt::Return(None) | Stmt::Break(None) | Stmt::Continue => {}
        }
    }

    pub(super) fn scan_type(&mut self, ty: &TypeExpr) {
        match ty {
            TypeExpr::Named { path, args } => {
                if let Some(last) = path.last() {
                    if matches!(last.as_str(), "Qubit" | "QReg" | "CVReg") {
                        self.add_effect(EffectKey::Quantum);
                    }
                }
                for a in args {
                    self.scan_type_arg(a);
                }
            }
            TypeExpr::Array { elem, len } => {
                self.scan_type(elem);
                if let Some(l) = len {
                    self.scan_expr(&l.node);
                }
            }
            TypeExpr::Tuple(xs) => {
                for x in xs {
                    self.scan_type(x);
                }
            }
            TypeExpr::Fn { params, ret } => {
                for p in params {
                    self.scan_type(p);
                }
                self.scan_type(ret);
            }
            TypeExpr::Circuit { input, output } => {
                self.scan_type(input);
                self.scan_type(output);
            }
            TypeExpr::Share { inner, threshold } => {
                self.scan_type(inner);
                self.scan_expr(&threshold.node);
            }
            TypeExpr::Bits(Some(e)) | TypeExpr::Word(e) => self.scan_expr(&e.node),
            TypeExpr::Bits(None) => {}
        }
    }

    fn scan_type_arg(&mut self, arg: &TypeArg) {
        match arg {
            TypeArg::Type(t) => self.scan_type(t),
            TypeArg::Expr(e) => self.scan_expr(&e.node),
            TypeArg::Named { value, .. } => self.scan_type_arg(value),
            TypeArg::Star => {}
        }
    }

    pub(super) fn scan_expr(&mut self, expr: &Expr) {
        match expr {
            Expr::InlineSample(e) | Expr::Prob(e) => {
                self.add_effect(EffectKey::Prob);
                self.scan_expr(&e.node);
            }
            Expr::Binary { op, lhs, rhs } => {
                if *op == BinOp::Tensor {
                    self.add_effect(EffectKey::Quantum);
                }
                self.scan_expr(&lhs.node);
                self.scan_expr(&rhs.node);
            }
            Expr::Call { callee, using, args } => {
                if is_io_expr(&callee.node) {
                    self.add_effect(EffectKey::Io);
                }
                if let Some(name) = callee_base_name(&callee.node) {
                    if self.declared_oracles.contains(name) {
                        self.add_effect(EffectKey::Oracle(name.to_string()));
                    }
                    if matches!(
                        name,
                        "measure" | "measure_proj" | "apply" | "ctrl" | "adjoint" | "QROM" | "qrom"
                    ) {
                        self.add_effect(EffectKey::Quantum);
                    }
                }
                self.scan_expr(&callee.node);
                for (_, e) in using {
                    self.scan_expr(&e.node);
                }
                for a in args {
                    self.scan_expr(&a.value.node);
                }
            }
            Expr::Field { base, .. } => self.scan_expr(&base.node),
            Expr::Unary { expr, .. } | Expr::Card(expr) => self.scan_expr(&expr.node),
            Expr::Index { base, index } => {
                self.scan_expr(&base.node);
                self.scan_expr(&index.node);
            }
            Expr::Slice { base, start, end, .. } => {
                self.scan_expr(&base.node);
                if let Some(s) = start {
                    self.scan_expr(&s.node);
                }
                if let Some(e) = end {
                    self.scan_expr(&e.node);
                }
            }
            Expr::Range { start, end, .. } => {
                self.scan_expr(&start.node);
                self.scan_expr(&end.node);
            }
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
                for x in xs {
                    self.scan_expr(&x.node);
                }
            }
            Expr::Map(pairs) => {
                for (k, v) in pairs {
                    self.scan_expr(&k.node);
                    self.scan_expr(&v.node);
                }
            }
            Expr::ListComp { elem, iter, filter, .. }
            | Expr::SetComp { elem, iter, filter, .. } => {
                self.scan_expr(&elem.node);
                self.scan_expr(&iter.node);
                if let Some(f) = filter {
                    self.scan_expr(&f.node);
                }
            }
            Expr::Lambda { body: LambdaBody::Expr(e), .. } => self.scan_expr(&e.node),
            Expr::Lambda { body: LambdaBody::Block(stmts), .. } => self.scan_stmts(stmts),
            Expr::IfExpr { cond, then_expr, else_expr } => {
                self.scan_expr(&cond.node);
                self.scan_expr(&then_expr.node);
                self.scan_expr(&else_expr.node);
            }
            Expr::Realizes { proto, func } => {
                self.scan_expr(&proto.node);
                self.scan_expr(&func.node);
            }
            Expr::Indiff {
                construction,
                ideal,
                simulator,
            } => {
                self.scan_expr(&construction.node);
                self.scan_expr(&ideal.node);
                if let Some(sim) = simulator {
                    self.scan_expr(&sim.node);
                }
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
}
