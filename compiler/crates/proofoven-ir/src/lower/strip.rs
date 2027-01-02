use proofoven_syntax::*;

// ---------------------------------------------------------------------------
// Non-semantic stripping (zero-effect proof purity invariant)
// ---------------------------------------------------------------------------

fn strip_attrs(attrs: &mut Vec<Attr>) -> usize {
    let before = attrs.len();
    attrs.retain(|a| a.name != "device");
    before - attrs.len()
}

fn is_non_semantic_stmt(stmt: &Stmt) -> bool {
    matches!(
        stmt,
        Stmt::Print(_)
            | Stmt::Log(_)
            | Stmt::Time { .. }
            | Stmt::BigO { .. }
            | Stmt::Plot { .. }
    )
}

pub(super) fn strip_top_decls(decls: &mut Vec<Spanned<TopDecl>>) -> usize {
    let mut count = 0;
    let mut kept = Vec::with_capacity(decls.len());
    for mut item in decls.drain(..) {
        match &mut item.node {
            TopDecl::Test { .. } | TopDecl::Property { .. } | TopDecl::Bench { .. } => {
                count += 1;
                continue;
            }
            TopDecl::Stmt(s) if is_non_semantic_stmt(s) => {
                count += 1;
                continue;
            }
            TopDecl::Module { attrs, body, .. } => {
                count += strip_attrs(attrs);
                count += strip_top_decls(body);
            }
            TopDecl::Algebra { attrs, body, .. }
            | TopDecl::Scheme { attrs, body, .. } => {
                count += strip_attrs(attrs);
                count += strip_top_decls(body);
            }
            TopDecl::Impl { .. } => {
                // D1: `impl` blocks are ignored and never lowered into semantic code.
                count += 1;
                continue;
            }
            TopDecl::Struct { attrs, .. }
            | TopDecl::Enum { attrs, .. }
            | TopDecl::Sketch { attrs, .. } => {
                count += strip_attrs(attrs);
            }
            TopDecl::SBox { attrs, body, .. }
            | TopDecl::Stub { attrs, body, .. }
            | TopDecl::Oracle { attrs, body, .. }
            | TopDecl::Simulator { attrs, body, .. }
            | TopDecl::Detector { attrs, body, .. }
            | TopDecl::AttackModel { attrs, body, .. }
            | TopDecl::Fn { attrs, body, .. } => {
                count += strip_attrs(attrs);
                count += strip_stmts(body);
            }
            TopDecl::Assumption { attrs, body, games, .. } => {
                count += strip_attrs(attrs);
                count += strip_stmts(body);
                count += strip_top_decls(games);
            }
            TopDecl::Reduction { attrs, assumption, body, methods, .. } => {
                count += strip_attrs(attrs);
                if let Some(a) = assumption {
                    count += strip_expr_nested(&mut a.node);
                }
                count += strip_stmts(body);
                count += strip_top_decls(methods);
            }
            TopDecl::Functionality { attrs, body, .. }
            | TopDecl::Protocol { attrs, body, .. } => {
                count += strip_attrs(attrs);
                count += strip_proto_stmts(body);
            }
            TopDecl::ZkTx { attrs, requires, .. } => {
                count += strip_attrs(attrs);
                count += strip_stmts(requires);
            }
            TopDecl::Game { attrs, patches, body, .. } => {
                count += strip_attrs(attrs);
                count += strip_game_patches(patches);
                count += strip_stmts(body);
            }
            TopDecl::Scenario { attrs, attacks, steps, .. } => {
                count += strip_attrs(attrs);
                for atk in attacks.iter_mut() {
                    count += strip_stmts(&mut atk.node.body);
                }
                count += strip_stmts(steps);
            }
            TopDecl::Lemma { attrs, proof, .. } => {
                count += strip_attrs(attrs);
                count += strip_proof_items(proof);
            }
            TopDecl::Theorem { attrs, proof, refine, .. } => {
                count += strip_attrs(attrs);
                count += strip_proof_items(proof);
                count += strip_stmts(refine);
            }
            TopDecl::Refine { body, .. } => {
                count += strip_stmts(body);
            }
            TopDecl::Stmt(s) => {
                count += strip_stmt_nested(s);
            }
            TopDecl::SchemeAlias { attrs, .. } => {
                count += strip_attrs(attrs);
            }
            TopDecl::Level(_)
            | TopDecl::Import(_)
            | TopDecl::SecParam { .. }
            | TopDecl::Const { .. }
            | TopDecl::TypeAlias { .. } => {}
        }
        kept.push(item);
    }
    *decls = kept;
    count
}

fn strip_proto_stmts(stmts: &mut Vec<Spanned<ProtoStmt>>) -> usize {
    let mut count = 0;
    let mut kept = Vec::with_capacity(stmts.len());
    for mut item in stmts.drain(..) {
        match &mut item.node {
            ProtoStmt::Stmt(s) if is_non_semantic_stmt(s) => {
                count += 1;
                continue;
            }
            ProtoStmt::Stmt(s) => {
                count += strip_stmt_nested(s);
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                count += strip_proto_stmts(body);
            }
            ProtoStmt::PartyBlock { body, .. }
            | ProtoStmt::OnHandler { body, .. } => {
                count += strip_stmts(body);
            }
            ProtoStmt::SendArrow { msg, .. } => {
                count += strip_expr_nested(&mut msg.node);
            }
            ProtoStmt::State(fields) => {
                for (_, e) in fields.iter_mut() {
                    count += strip_expr_nested(&mut e.node);
                }
            }
        }
        kept.push(item);
    }
    *stmts = kept;
    count
}

fn strip_game_patches(patches: &mut Vec<Spanned<GamePatch>>) -> usize {
    let mut count = 0;
    let mut kept = Vec::with_capacity(patches.len());
    for mut item in patches.drain(..) {
        match &mut item.node {
            GamePatch::Stmt(s) if is_non_semantic_stmt(s) => {
                count += 1;
                continue;
            }
            GamePatch::Stmt(s) => count += strip_stmt_nested(s),
            GamePatch::OnHandler { guard, body, .. } => {
                if let Some(g) = guard {
                    count += strip_expr_nested(&mut g.node);
                }
                count += strip_stmts(body);
            }
            GamePatch::Replace { target, replacement } => {
                count += strip_expr_nested(&mut target.node);
                count += strip_expr_nested(&mut replacement.node);
            }
        }
        kept.push(item);
    }
    *patches = kept;
    count
}

fn strip_proof_items(items: &mut Vec<Spanned<ProofItem>>) -> usize {
    let mut count = 0;
    let mut kept = Vec::with_capacity(items.len());
    for mut item in items.drain(..) {
        match &mut item.node {
            ProofItem::Stmt(s) if is_non_semantic_stmt(s) => {
                count += 1;
                continue;
            }
            ProofItem::Stmt(s) => count += strip_stmt_nested(s),
            ProofItem::Case { body, .. } => count += strip_proof_items(body),
            ProofItem::Game { patches, body, .. } => {
                count += strip_game_patches(patches);
                count += strip_stmts(body);
            }
            ProofItem::HopChain { start, hops } => {
                count += strip_expr_nested(&mut start.node);
                for h in hops.iter_mut() {
                    count += strip_expr_nested(&mut h.target.node);
                    for a in h.strategy.args.iter_mut() {
                        count += strip_expr_nested(&mut a.node);
                    }
                    if let Some(loss) = h.loss.as_mut() {
                        count += strip_expr_nested(&mut loss.node);
                    }
                }
            }
            ProofItem::ByStrategy(strat) => {
                for a in strat.args.iter_mut() {
                    count += strip_expr_nested(&mut a.node);
                }
            }
            ProofItem::CheckBound { lhs, rhs } => {
                count += strip_expr_nested(&mut lhs.node);
                count += strip_expr_nested(&mut rhs.node);
            }
        }
        kept.push(item);
    }
    *items = kept;
    count
}

fn strip_stmts(stmts: &mut Vec<Spanned<Stmt>>) -> usize {
    let mut count = 0;
    let mut kept = Vec::with_capacity(stmts.len());
    for mut item in stmts.drain(..) {
        if is_non_semantic_stmt(&item.node) {
            count += 1;
            continue;
        }
        count += strip_stmt_nested(&mut item.node);
        kept.push(item);
    }
    *stmts = kept;
    count
}

fn strip_stmt_nested(stmt: &mut Stmt) -> usize {
    let mut count = 0;
    match stmt {
        Stmt::Assign { value, .. } => count += strip_expr_nested(&mut value.node),
        Stmt::Sample { dist, .. } => count += strip_expr_nested(&mut dist.node),
        Stmt::Recv { source, .. } => count += strip_expr_nested(&mut source.node),
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            count += strip_expr_nested(&mut cond.node);
        }
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
            count += strip_expr_nested(&mut e.node);
        }
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            count += strip_expr_nested(&mut msg.node);
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
            count += strip_expr_nested(&mut e.node);
        }
        Stmt::Leak(args) => {
            for a in args.iter_mut() {
                count += strip_expr_nested(&mut a.value.node);
            }
        }
        Stmt::For { iter, body, .. } => {
            count += strip_expr_nested(&mut iter.node);
            count += strip_stmts(body);
        }
        Stmt::While { cond, expected_iters, body } => {
            count += strip_expr_nested(&mut cond.node);
            if let Some(e) = expected_iters.as_mut() {
                count += strip_expr_nested(&mut e.node);
            }
            count += strip_stmts(body);
        }
        Stmt::Loop { body } => count += strip_stmts(body),
        Stmt::If { cond, then_branch, else_branch } => {
            count += strip_expr_nested(&mut cond.node);
            count += strip_stmts(then_branch);
            if let Some(eb) = else_branch.as_mut() {
                count += strip_stmts(eb);
            }
        }
        Stmt::Match { scrutinee, arms } => {
            count += strip_expr_nested(&mut scrutinee.node);
            for (_, body) in arms.iter_mut() {
                count += strip_stmts(body);
            }
        }
        Stmt::StepRound { round } => count += strip_expr_nested(&mut round.node),
        Stmt::Print(_)
        | Stmt::Log(_)
        | Stmt::Time { .. }
        | Stmt::BigO { .. }
        | Stmt::Plot { .. }
        | Stmt::Return(None)
        | Stmt::Break(None)
        | Stmt::Abort(_)
        | Stmt::Continue => {}
    }
    count
}

fn strip_expr_nested(expr: &mut Expr) -> usize {
    let mut count = 0;
    match expr {
        Expr::Lambda { body: LambdaBody::Block(stmts), .. } => {
            count += strip_stmts(stmts);
        }
        Expr::Lambda { body: LambdaBody::Expr(e), .. } => {
            count += strip_expr_nested(&mut e.node);
        }
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => count += strip_expr_nested(&mut expr.node),
        Expr::Binary { lhs, rhs, .. } => {
            count += strip_expr_nested(&mut lhs.node);
            count += strip_expr_nested(&mut rhs.node);
        }
        Expr::Call { callee, using, args } => {
            count += strip_expr_nested(&mut callee.node);
            for (_, e) in using.iter_mut() {
                count += strip_expr_nested(&mut e.node);
            }
            for a in args.iter_mut() {
                count += strip_expr_nested(&mut a.value.node);
            }
        }
        Expr::Field { base, .. } => count += strip_expr_nested(&mut base.node),
        Expr::Index { base, index } => {
            count += strip_expr_nested(&mut base.node);
            count += strip_expr_nested(&mut index.node);
        }
        Expr::Slice { base, start, end, .. } => {
            count += strip_expr_nested(&mut base.node);
            if let Some(s) = start.as_mut() {
                count += strip_expr_nested(&mut s.node);
            }
            if let Some(e) = end.as_mut() {
                count += strip_expr_nested(&mut e.node);
            }
        }
        Expr::Range { start, end, .. } => {
            count += strip_expr_nested(&mut start.node);
            count += strip_expr_nested(&mut end.node);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs.iter_mut() {
                count += strip_expr_nested(&mut x.node);
            }
        }
        Expr::Map(pairs) => {
            for (k, v) in pairs.iter_mut() {
                count += strip_expr_nested(&mut k.node);
                count += strip_expr_nested(&mut v.node);
            }
        }
        Expr::ListComp { elem, iter, filter, .. }
        | Expr::SetComp { elem, iter, filter, .. } => {
            count += strip_expr_nested(&mut elem.node);
            count += strip_expr_nested(&mut iter.node);
            if let Some(f) = filter.as_mut() {
                count += strip_expr_nested(&mut f.node);
            }
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            count += strip_expr_nested(&mut cond.node);
            count += strip_expr_nested(&mut then_expr.node);
            count += strip_expr_nested(&mut else_expr.node);
        }
        Expr::Realizes { proto, func } => {
            count += strip_expr_nested(&mut proto.node);
            count += strip_expr_nested(&mut func.node);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            count += strip_expr_nested(&mut construction.node);
            count += strip_expr_nested(&mut ideal.node);
            if let Some(sim) = simulator.as_mut() {
                count += strip_expr_nested(&mut sim.node);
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
    count
}
