use super::nonce_schedule::{check_calls_in_stmts, CandidateFn};
use super::nonce_schedule_scan::expr_calls_cand;
use proofoven_syntax::{
    AttackAction, GamePatch, InputBindKind, ProofItem, ProtoStmt, Spanned, TheoremHeaders, TopDecl,
};

pub(super) fn check_calls_in_decls(
    items: &[Spanned<TopDecl>],
    cand: &CandidateFn<'_>,
    call_count: &mut usize,
    ok: &mut bool,
) {
    for item in items {
        if !*ok {
            return;
        }
        match &item.node {
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Impl { body, .. } => check_calls_in_decls(body, cand, call_count, ok),
            TopDecl::Fn { body, .. }
            | TopDecl::Simulator { body, .. }
            | TopDecl::Oracle { body, .. }
            | TopDecl::Test { body, .. }
            | TopDecl::Property { body, .. }
            | TopDecl::Bench { body, .. }
            | TopDecl::Detector { body, .. }
            | TopDecl::AttackModel { body, .. }
            | TopDecl::Refine { body, .. }
            | TopDecl::Stub { body, .. } => check_calls_in_stmts(body, cand, 0, call_count, ok),
            TopDecl::Reduction {
                assumption,
                body,
                methods,
                ..
            } => {
                if assumption.as_ref().is_some_and(|e| expr_calls_cand(&e.node, cand)) {
                    *ok = false;
                    return;
                }
                check_calls_in_stmts(body, cand, 0, call_count, ok);
                check_calls_in_decls(methods, cand, call_count, ok);
            }
            TopDecl::Assumption { body, games, .. } => {
                check_calls_in_stmts(body, cand, 0, call_count, ok);
                check_calls_in_decls(games, cand, call_count, ok);
            }
            TopDecl::Const { value, .. } | TopDecl::SchemeAlias { value, .. } => {
                if expr_calls_cand(&value.node, cand) {
                    *ok = false;
                }
            }
            TopDecl::SBox {
                where_binds,
                table,
                body,
                ..
            } => {
                if where_binds.iter().any(|(_, e)| expr_calls_cand(&e.node, cand))
                    || table
                        .as_ref()
                        .is_some_and(|xs| xs.iter().any(|e| expr_calls_cand(&e.node, cand)))
                {
                    *ok = false;
                    return;
                }
                check_calls_in_stmts(body, cand, 0, call_count, ok);
            }
            TopDecl::ZkTx {
                state, requires, ..
            } => {
                if state.iter().any(|(_, e)| expr_calls_cand(&e.node, cand)) {
                    *ok = false;
                    return;
                }
                check_calls_in_stmts(requires, cand, 0, call_count, ok);
            }
            TopDecl::Game { patches, body, .. } => {
                check_calls_in_stmts(body, cand, 0, call_count, ok);
                check_calls_in_patches(patches, cand, call_count, ok);
            }
            TopDecl::Protocol {
                realizes,
                requires,
                assuming,
                oracles,
                body,
                cohorts,
                ..
            } => {
                if realizes.as_ref().is_some_and(|e| expr_calls_cand(&e.node, cand))
                    || requires.iter().any(|e| expr_calls_cand(&e.node, cand))
                    || assuming.iter().any(|e| expr_calls_cand(&e.node, cand))
                    || oracles.iter().any(|(_, e)| expr_calls_cand(&e.node, cand))
                    || cohorts.iter().any(|c| {
                        expr_calls_cand(&c.node.size.node, cand)
                            || c.node
                                .threshold
                                .as_ref()
                                .is_some_and(|t| expr_calls_cand(&t.node, cand))
                    })
                {
                    *ok = false;
                    return;
                }
                check_calls_in_proto(body, cand, 0, call_count, ok);
            }
            TopDecl::Functionality {
                state,
                body,
                cohorts,
                ..
            } => {
                if state.iter().any(|(_, e)| expr_calls_cand(&e.node, cand))
                    || cohorts.iter().any(|c| {
                        expr_calls_cand(&c.node.size.node, cand)
                            || c.node
                                .threshold
                                .as_ref()
                                .is_some_and(|t| expr_calls_cand(&t.node, cand))
                    })
                {
                    *ok = false;
                    return;
                }
                check_calls_in_proto(body, cand, 0, call_count, ok);
            }
            TopDecl::Scenario {
                target,
                inputs,
                attacks,
                steps,
                expects,
                ..
            } => {
                if expr_calls_cand(&target.node, cand)
                    || expects.iter().any(|e| expr_calls_cand(&e.node, cand))
                {
                    *ok = false;
                    return;
                }
                if !check_scenario_inputs_and_attacks(inputs, attacks, cand, call_count, ok) {
                    return;
                }
                check_calls_in_stmts(steps, cand, 0, call_count, ok);
            }
            TopDecl::Lemma { headers, proof, .. } => {
                check_headers(headers, cand, ok);
                check_proof_items(proof, cand, call_count, ok);
            }
            TopDecl::Theorem {
                headers,
                proof,
                refine,
                ..
            } => {
                check_headers(headers, cand, ok);
                check_proof_items(proof, cand, call_count, ok);
                check_calls_in_stmts(refine, cand, 0, call_count, ok);
            }
            TopDecl::Stmt(s) => {
                let sp = Spanned::new(s.clone(), item.span);
                check_calls_in_stmts(std::slice::from_ref(&sp), cand, 0, call_count, ok);
            }
            _ => {}
        }
    }
}

fn check_scenario_inputs_and_attacks(
    inputs: &[Spanned<proofoven_syntax::InputBind>],
    attacks: &[Spanned<proofoven_syntax::AttackBlock>],
    cand: &CandidateFn<'_>,
    call_count: &mut usize,
    ok: &mut bool,
) -> bool {
    for inp in inputs {
        let hit = match &inp.node.kind {
            InputBindKind::Exact(e) | InputBindKind::Generator(e) => {
                expr_calls_cand(&e.node, cand)
            }
            InputBindKind::Random { dist, constraint } => {
                expr_calls_cand(&dist.node, cand)
                    || constraint
                        .as_ref()
                        .is_some_and(|c| expr_calls_cand(&c.node, cand))
            }
            InputBindKind::Coins { round, value, .. } => {
                round.as_ref().is_some_and(|r| expr_calls_cand(&r.node, cand))
                    || expr_calls_cand(&value.node, cand)
            }
        };
        if hit {
            *ok = false;
            return false;
        }
    }
    for atk in attacks {
        check_calls_in_stmts(&atk.node.body, cand, 0, call_count, ok);
        if !*ok {
            return false;
        }
        for h in &atk.node.handlers {
            if h.args.iter().any(|a| expr_calls_cand(&a.value.node, cand)) {
                *ok = false;
                return false;
            }
            for act in &h.body {
                match act {
                    AttackAction::Forward { value } | AttackAction::Drop { value } => {
                        if expr_calls_cand(&value.node, cand) {
                            *ok = false;
                            return false;
                        }
                    }
                    AttackAction::Inject { value, args } => {
                        if expr_calls_cand(&value.node, cand)
                            || args.iter().any(|a| expr_calls_cand(&a.value.node, cand))
                        {
                            *ok = false;
                            return false;
                        }
                    }
                    AttackAction::Stmt(s) => {
                        check_calls_in_stmts(std::slice::from_ref(s), cand, 0, call_count, ok);
                        if !*ok {
                            return false;
                        }
                    }
                }
            }
        }
    }
    true
}

fn check_headers(headers: &TheoremHeaders, cand: &CandidateFn<'_>, ok: &mut bool) {
    if headers.requires.iter().any(|e| expr_calls_cand(&e.node, cand))
        || headers.assuming.iter().any(|e| expr_calls_cand(&e.node, cand))
        || headers.claim.as_ref().is_some_and(|e| expr_calls_cand(&e.node, cand))
        || headers.bound.as_ref().is_some_and(|e| expr_calls_cand(&e.node, cand))
    {
        *ok = false;
    }
}

fn check_calls_in_patches(
    patches: &[Spanned<GamePatch>],
    cand: &CandidateFn<'_>,
    call_count: &mut usize,
    ok: &mut bool,
) {
    for p in patches {
        if !*ok {
            return;
        }
        match &p.node {
            GamePatch::Replace {
                target,
                replacement,
            } => {
                if expr_calls_cand(&target.node, cand) || expr_calls_cand(&replacement.node, cand) {
                    *ok = false;
                    return;
                }
            }
            GamePatch::OnHandler {
                args, guard, body, ..
            } => {
                if args.iter().any(|a| expr_calls_cand(&a.node, cand))
                    || guard.as_ref().is_some_and(|g| expr_calls_cand(&g.node, cand))
                {
                    *ok = false;
                    return;
                }
                check_calls_in_stmts(body, cand, 0, call_count, ok);
            }
            GamePatch::Stmt(s) => {
                let sp = Spanned::new(s.clone(), p.span);
                check_calls_in_stmts(std::slice::from_ref(&sp), cand, 0, call_count, ok);
            }
        }
    }
}

fn check_proof_items(
    items: &[Spanned<ProofItem>],
    cand: &CandidateFn<'_>,
    call_count: &mut usize,
    ok: &mut bool,
) {
    for item in items {
        if !*ok {
            return;
        }
        match &item.node {
            ProofItem::Case { using, body, .. } => {
                if using.as_ref().is_some_and(|u| expr_calls_cand(&u.node, cand)) {
                    *ok = false;
                    return;
                }
                check_proof_items(body, cand, call_count, ok);
            }
            ProofItem::Game { patches, body, .. } => {
                check_calls_in_stmts(body, cand, 0, call_count, ok);
                check_calls_in_patches(patches, cand, call_count, ok);
            }
            ProofItem::HopChain { start, hops } => {
                if expr_calls_cand(&start.node, cand)
                    || hops.iter().any(|h| {
                        expr_calls_cand(&h.target.node, cand)
                            || h.loss.as_ref().is_some_and(|l| expr_calls_cand(&l.node, cand))
                            || h.strategy.args.iter().any(|a| expr_calls_cand(&a.node, cand))
                    })
                {
                    *ok = false;
                    return;
                }
            }
            ProofItem::ByStrategy(st) => {
                if st.args.iter().any(|a| expr_calls_cand(&a.node, cand))
                    || st.loss.as_ref().is_some_and(|l| expr_calls_cand(&l.node, cand))
                {
                    *ok = false;
                    return;
                }
            }
            ProofItem::CheckBound { lhs, rhs } => {
                if expr_calls_cand(&lhs.node, cand) || expr_calls_cand(&rhs.node, cand) {
                    *ok = false;
                    return;
                }
            }
            ProofItem::Stmt(s) => {
                let sp = Spanned::new(s.clone(), item.span);
                check_calls_in_stmts(std::slice::from_ref(&sp), cand, 0, call_count, ok);
            }
        }
    }
}

fn check_calls_in_proto(
    stmts: &[Spanned<ProtoStmt>],
    cand: &CandidateFn<'_>,
    loop_depth: usize,
    call_count: &mut usize,
    ok: &mut bool,
) {
    for item in stmts {
        if !*ok {
            return;
        }
        match &item.node {
            ProtoStmt::State(fields) => {
                if fields.iter().any(|(_, e)| expr_calls_cand(&e.node, cand)) {
                    *ok = false;
                    return;
                }
            }
            ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                check_calls_in_proto(body, cand, loop_depth, call_count, ok)
            }
            ProtoStmt::LoopRound { range, body, .. } => {
                if expr_calls_cand(&range.node, cand) {
                    *ok = false;
                    return;
                }
                check_calls_in_proto(body, cand, loop_depth + 1, call_count, ok)
            }
            ProtoStmt::PartyBlock { body, .. } => {
                check_calls_in_stmts(body, cand, loop_depth, call_count, ok)
            }
            ProtoStmt::OnHandler {
                args, guard, body, ..
            } => {
                if args.iter().any(|a| expr_calls_cand(&a.node, cand))
                    || guard.as_ref().is_some_and(|g| expr_calls_cand(&g.node, cand))
                {
                    *ok = false;
                    return;
                }
                check_calls_in_stmts(body, cand, loop_depth, call_count, ok)
            }
            ProtoStmt::SendArrow { msg, .. } => {
                if expr_calls_cand(&msg.node, cand) {
                    *ok = false;
                    return;
                }
            }
            ProtoStmt::Stmt(s) => {
                let sp = Spanned::new(s.clone(), item.span);
                check_calls_in_stmts(std::slice::from_ref(&sp), cand, loop_depth, call_count, ok);
            }
        }
    }
}
