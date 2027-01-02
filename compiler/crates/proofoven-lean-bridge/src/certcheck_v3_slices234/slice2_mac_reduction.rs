use proofoven_prover::bound_algebra::format_expr_compact;
use proofoven_syntax::{BinOp, Expr, Pattern, Spanned, Stmt, TopDecl, UnaryOp};
use std::collections::{BTreeMap, BTreeSet};

fn is_oracle_call_on_var(expr: &Expr, oracle_var: &str, arg_var: &str) -> bool {
    matches!(
        expr,
        Expr::Call { callee, args, .. }
            if matches!(&callee.node, Expr::Ident(n) if n == oracle_var)
                && args.len() == 1
                && matches!(&args[0].value.node, Expr::Ident(v) if v == arg_var)
    )
}

fn oracle_call_arg_ident<'a>(expr: &'a Expr, oracle_var: &str) -> Option<&'a str> {
    match expr {
        Expr::Call { callee, args, .. }
            if matches!(&callee.node, Expr::Ident(n) if n == oracle_var) && args.len() == 1 =>
        {
            match &args[0].value.node {
                Expr::Ident(v) => Some(v.as_str()),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Collect query IDs answered via `f(m_q)` inside an argument passed to `A.forge(...)`.
/// Returns `false` if the expression contains non-tag data (e.g. a constant `0x00..00` or
/// unqueried message) instead of genuine oracle responses `f(m_q)`.
fn collect_mac_answered_query_ids(
    expr: &Expr,
    oracle_var: &str,
    queried_msg_vars: &BTreeMap<String, usize>,
    query_tag_vars: &BTreeMap<String, usize>,
    out: &mut BTreeSet<usize>,
) -> bool {
    match expr {
        Expr::Ident(v) => {
            if let Some(&qid) = query_tag_vars.get(v) {
                out.insert(qid);
                true
            } else {
                false
            }
        }
        Expr::Call { .. } => {
            if let Some(arg_v) = oracle_call_arg_ident(expr, oracle_var)
                && let Some(&qid) = queried_msg_vars.get(arg_v)
            {
                out.insert(qid);
                true
            } else {
                false
            }
        }
        Expr::Tuple(elems) | Expr::List(elems) => {
            !elems.is_empty()
                && elems.iter().all(|e| {
                    collect_mac_answered_query_ids(
                        &e.node,
                        oracle_var,
                        queried_msg_vars,
                        query_tag_vars,
                        out,
                    )
                })
        }
        _ => false,
    }
}

fn is_single_forged_tag_check(
    expr: &Expr,
    oracle_var: &str,
    forged_msg: &str,
    forged_tag: &str,
    forged_oracle_tag_vars: &BTreeSet<String>,
    tag_eq_vars: &BTreeSet<String>,
) -> bool {
    match expr {
        Expr::Ident(v) => tag_eq_vars.contains(v),
        Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } => {
            let is_forged_tag = |e: &Expr| matches!(e, Expr::Ident(v) if v == forged_tag);
            let is_forged_eval = |e: &Expr| {
                is_oracle_call_on_var(e, oracle_var, forged_msg)
                    || matches!(e, Expr::Ident(v) if forged_oracle_tag_vars.contains(v))
            };
            (is_forged_tag(&lhs.node) && is_forged_eval(&rhs.node))
                || (is_forged_eval(&lhs.node) && is_forged_tag(&rhs.node))
        }
        _ => false,
    }
}

enum MacFreshConjunct {
    Valid,
    IncompleteSet,
    NotFresh,
}

fn classify_single_fresh_guard(
    expr: &Expr,
    forged_msg: &str,
    all_query_sets: &BTreeMap<String, BTreeSet<usize>>,
    valid_query_sets: &BTreeSet<String>,
    fresh_vars: &BTreeSet<String>,
    incomplete_fresh_vars: &BTreeSet<String>,
) -> MacFreshConjunct {
    match expr {
        Expr::Ident(v) if fresh_vars.contains(v) => MacFreshConjunct::Valid,
        Expr::Ident(v) if incomplete_fresh_vars.contains(v) => MacFreshConjunct::IncompleteSet,
        Expr::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => match &inner.node {
            Expr::Binary {
                op: BinOp::In,
                lhs,
                rhs,
            } if matches!(&lhs.node, Expr::Ident(m) if m == forged_msg) => match &rhs.node {
                Expr::Ident(q) if valid_query_sets.contains(q) => MacFreshConjunct::Valid,
                Expr::Ident(q) if all_query_sets.contains_key(q) => MacFreshConjunct::IncompleteSet,
                _ => MacFreshConjunct::NotFresh,
            },
            _ => MacFreshConjunct::NotFresh,
        },
        _ => MacFreshConjunct::NotFresh,
    }
}

fn flatten_and_conjuncts<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::Binary {
        op: BinOp::And,
        lhs,
        rhs,
    } = expr
    {
        flatten_and_conjuncts(&lhs.node, out);
        flatten_and_conjuncts(&rhs.node, out);
    } else {
        out.push(expr);
    }
}

/// AUD-KRN-03 / G4 / RT2-1-4: True EUF-CMA oracle simulation & dataflow verification for
/// `R_Mac(A)` (`for PRF(F)`):
/// - Targets `expected_assumption`,
/// - Actually simulates the MAC tagging oracle: invokes `m_q <- A.query()` (at least once),
///   computes `t_q = f(m_q)` using the challenge oracle `f`, and passes the resulting oracle
///   tag(s) into `(m, t) <- A.forge(t_q)` (rejecting constant/unanswered `A.forge(0)`!),
/// - Evaluates `f(m_star)` using the adversary's actual forgery message `m_star` and compares
///   it with `t_star`,
/// - Checks `not (m_star in Q)` on the actual forgery message `m_star` and query set `Q` tracking
///   every queried `m_q` by call-site query ID (returns `Ok(false)` when freshness guard is
///   omitted or `Q` omits a queried message so `check_mac_cert_v3` + Lean 4 reject with a
///   `ReplayForger` counterexample).
pub(super) fn validate_mac_reduction(
    decls: &[&Spanned<TopDecl>],
    reduction_name: &str,
    expected_assumption: &str,
) -> Result<bool, String> {
    let red = decls.iter().find_map(|d| match &d.node {
        TopDecl::Reduction {
            name,
            params,
            assumption,
            body,
            methods,
            ..
        } if name == reduction_name => Some((
            params
                .first()
                .map(|p| p.name.clone())
                .unwrap_or_else(|| "A".to_string()),
            assumption
                .as_ref()
                .map(|a| format_expr_compact(&a.node)),
            body.as_slice(),
            methods.as_slice(),
        )),
        _ => None,
    });
    let Some((adv_var, red_assump, red_body, methods)) = red else {
        return Err(format!(
            "MAC reduction `{reduction_name}` not found in module scope"
        ));
    };
    if let Some(ra) = red_assump {
        if ra != expected_assumption {
            return Err(format!(
                "MAC reduction `{reduction_name}` targets `{ra}`, expected `{expected_assumption}`"
            ));
        }
    }

    let (oracle_var, stmts): (String, &[Spanned<Stmt>]) = methods
        .iter()
        .find_map(|m| match &m.node {
            TopDecl::Fn {
                name, params, body, ..
            } if name == "distinguish" => Some((
                params
                    .first()
                    .map(|p| p.name.clone())
                    .unwrap_or_else(|| "f".to_string()),
                body.as_slice(),
            )),
            _ => None,
        })
        .unwrap_or_else(|| ("f".to_string(), red_body));

    let mut next_query_id = 0usize;
    let mut query_sets: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    let mut queried_msg_vars: BTreeMap<String, usize> = BTreeMap::new();
    let mut all_queried_ids: BTreeSet<usize> = BTreeSet::new();
    let mut query_tag_vars: BTreeMap<String, usize> = BTreeMap::new();
    let mut forged_pair: Option<(String, String)> = None;
    let mut forged_oracle_tag_vars: BTreeSet<String> = BTreeSet::new();
    let mut tag_eq_vars: BTreeSet<String> = BTreeSet::new();
    let mut fresh_vars: BTreeSet<String> = BTreeSet::new();
    let mut incomplete_fresh_vars: BTreeSet<String> = BTreeSet::new();
    let mut ret_verified: Option<(bool, bool)> = None;

    let clear_var = |v: &str,
                     query_sets: &mut BTreeMap<String, BTreeSet<usize>>,
                     queried_msg_vars: &mut BTreeMap<String, usize>,
                     query_tag_vars: &mut BTreeMap<String, usize>,
                     forged_pair: &mut Option<(String, String)>,
                     forged_oracle_tag_vars: &mut BTreeSet<String>,
                     tag_eq_vars: &mut BTreeSet<String>,
                     fresh_vars: &mut BTreeSet<String>,
                     incomplete_fresh_vars: &mut BTreeSet<String>| {
        query_sets.remove(v);
        queried_msg_vars.remove(v);
        query_tag_vars.remove(v);
        forged_oracle_tag_vars.remove(v);
        tag_eq_vars.remove(v);
        fresh_vars.remove(v);
        incomplete_fresh_vars.remove(v);
        if let Some((ref fm, ref ft)) = *forged_pair {
            if fm == v || ft == v {
                *forged_pair = None;
            }
        }
    };

    fn collect_pattern_idents(pat: &Pattern, out: &mut Vec<String>) {
        match pat {
            Pattern::Ident(v) => out.push(v.clone()),
            Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
                for p in ps {
                    collect_pattern_idents(p, out);
                }
            }
            Pattern::Index { base, .. }
            | Pattern::Field { base, .. }
            | Pattern::Place { root: base, .. } => {
                out.push(base.clone());
            }
            Pattern::Wildcard | Pattern::Literal(_) => {}
        }
    }

    for sp in stmts {
        if ret_verified.is_some() {
            return Err(format!(
                "MAC reduction `{reduction_name}` has unreachable statement after return"
            ));
        }
        match &sp.node {
            // RT-GW1-8: Handle `Stmt::Assign` (`=`) and `Stmt::Recv` (`<-`) identically so
            // `A.query()`, `A.forge(...)`, `f(m_q)`, and `Q` updates can NEVER diverge!
            Stmt::Assign {
                pattern,
                value: rhs,
                ..
            }
            | Stmt::Recv {
                pattern,
                source: rhs,
                ..
            } => {
                if let Expr::Call { callee, args, .. } = &rhs.node {
                    let is_adv_query = matches!(
                        &callee.node,
                        Expr::Field { base, field }
                            if matches!(&base.node, Expr::Ident(o) if o == &adv_var)
                                && matches!(field.as_str(), "query" | "choose" | "sign_query")
                    );
                    let is_adv_forge = matches!(
                        &callee.node,
                        Expr::Field { base, field }
                            if matches!(&base.node, Expr::Ident(o) if o == &adv_var)
                                && matches!(field.as_str(), "forge" | "output" | "run")
                    ) || matches!(&callee.node, Expr::Ident(o) if o == &adv_var);

                    if is_adv_query {
                        let Pattern::Ident(mq) = pattern else {
                            return Err(format!(
                                "MAC reduction `{reduction_name}` `{adv_var}.query()` must bind a message identifier"
                            ));
                        };
                        clear_var(
                            mq,
                            &mut query_sets,
                            &mut queried_msg_vars,
                            &mut query_tag_vars,
                            &mut forged_pair,
                            &mut forged_oracle_tag_vars,
                            &mut tag_eq_vars,
                            &mut fresh_vars,
                            &mut incomplete_fresh_vars,
                        );
                        next_query_id += 1;
                        let qid = next_query_id;
                        queried_msg_vars.insert(mq.clone(), qid);
                        all_queried_ids.insert(qid);
                        continue;
                    } else if is_adv_forge {
                        // RT2-1-4: Require true EUF-CMA tagging oracle simulation BEFORE `A.forge`:
                        // at least one `m_q <- A.query()` (or `=`), every queried `m_q` answered via `f(m_q)`,
                        // and the resulting oracle tag(s) passed into `A.forge(...)` (NEVER constants!).
                        if all_queried_ids.is_empty() {
                            return Err(format!(
                                "MAC reduction `{reduction_name}` never invokes `{adv_var}.query()` before `{adv_var}.forge(...)` (must simulate the EUF-CMA tagging oracle)"
                            ));
                        }
                        if args.is_empty() {
                            return Err(format!(
                                "MAC reduction `{reduction_name}` `{adv_var}.forge()` must receive the oracle tag `t_q = {oracle_var}(m_q)` answering `{adv_var}.query()`"
                            ));
                        }
                        let mut answered_ids = BTreeSet::new();
                        for arg in args {
                            if !collect_mac_answered_query_ids(
                                &arg.value.node,
                                &oracle_var,
                                &queried_msg_vars,
                                &query_tag_vars,
                                &mut answered_ids,
                            ) {
                                return Err(format!(
                                    "MAC reduction `{reduction_name}` passes non-oracle tag `{}` to `{adv_var}.forge(...)` (must pass `t_q = {oracle_var}(m_q)` for queried message `m_q`)",
                                    format_expr_compact(&arg.value.node)
                                ));
                            }
                        }
                        if answered_ids.is_empty() || !all_queried_ids.is_subset(&answered_ids) {
                            return Err(format!(
                                "MAC reduction `{reduction_name}` fails to answer every `{adv_var}.query()` with `{oracle_var}(m_q)` before `{adv_var}.forge(...)`"
                            ));
                        }

                        match pattern {
                            Pattern::Tuple(ps) if ps.len() == 2 => {
                                if let (Pattern::Ident(m_star), Pattern::Ident(t_star)) =
                                    (&ps[0], &ps[1])
                                {
                                    if m_star == t_star {
                                        return Err(format!(
                                            "MAC reduction `{reduction_name}` binds identical forgery message and tag `{m_star}`"
                                        ));
                                    }
                                    clear_var(
                                        m_star,
                                        &mut query_sets,
                                        &mut queried_msg_vars,
                                        &mut query_tag_vars,
                                        &mut forged_pair,
                                        &mut forged_oracle_tag_vars,
                                        &mut tag_eq_vars,
                                        &mut fresh_vars,
                                        &mut incomplete_fresh_vars,
                                    );
                                    clear_var(
                                        t_star,
                                        &mut query_sets,
                                        &mut queried_msg_vars,
                                        &mut query_tag_vars,
                                        &mut forged_pair,
                                        &mut forged_oracle_tag_vars,
                                        &mut tag_eq_vars,
                                        &mut fresh_vars,
                                        &mut incomplete_fresh_vars,
                                    );
                                    forged_pair = Some((m_star.clone(), t_star.clone()));
                                    continue;
                                } else {
                                    return Err(format!(
                                        "MAC reduction `{reduction_name}` adversary forgery must bind `(m, t)` identifiers"
                                    ));
                                }
                            }
                            _ => {
                                return Err(format!(
                                    "MAC reduction `{reduction_name}` adversary forgery must destructure `(m, t)`"
                                ));
                            }
                        }
                    }
                }

                if let Pattern::Ident(v) = pattern {
                    // Compute new provenance BEFORE clearing `v` so `Q = Q union {m_q}` reads old `Q`.
                    let new_qset: Option<BTreeSet<usize>> = match &rhs.node {
                        Expr::Set(elems) => {
                            let mut s = BTreeSet::new();
                            let mut all_ok = true;
                            for it in elems {
                                if let Expr::Ident(m) = &it.node
                                    && let Some(&qid) = queried_msg_vars.get(m)
                                {
                                    s.insert(qid);
                                } else {
                                    all_ok = false;
                                }
                            }
                            if elems.is_empty() || all_ok {
                                Some(s)
                            } else {
                                None
                            }
                        }
                        Expr::Binary {
                            op: BinOp::Union,
                            lhs,
                            rhs: union_rhs,
                        } => {
                            let update_set = |base_expr: &Expr,
                                              added_expr: &Expr,
                                              qs: &BTreeMap<String, BTreeSet<usize>>,
                                              qmsgs: &BTreeMap<String, usize>|
                             -> Option<BTreeSet<usize>> {
                                let Expr::Ident(base_q) = base_expr else {
                                    return None;
                                };
                                let mut elems = qs.get(base_q)?.clone();
                                match added_expr {
                                    Expr::Set(items) => {
                                        for it in items {
                                            if let Expr::Ident(m) = &it.node
                                                && let Some(&qid) = qmsgs.get(m)
                                            {
                                                elems.insert(qid);
                                            }
                                        }
                                    }
                                    Expr::Ident(m) => {
                                        if let Some(&qid) = qmsgs.get(m) {
                                            elems.insert(qid);
                                        }
                                    }
                                    _ => {}
                                }
                                Some(elems)
                            };
                            update_set(&lhs.node, &union_rhs.node, &query_sets, &queried_msg_vars)
                                .or_else(|| {
                                    update_set(
                                        &union_rhs.node,
                                        &lhs.node,
                                        &query_sets,
                                        &queried_msg_vars,
                                    )
                                })
                        }
                        Expr::Ident(src) => query_sets.get(src).cloned(),
                        _ => None,
                    };

                    let new_query_msg: Option<usize> = match &rhs.node {
                        Expr::Ident(src) => queried_msg_vars.get(src).copied(),
                        _ => None,
                    };

                    let new_query_tag: Option<usize> =
                        if let Some(arg_v) = oracle_call_arg_ident(&rhs.node, &oracle_var) {
                            queried_msg_vars.get(arg_v).copied()
                        } else if let Expr::Ident(src) = &rhs.node {
                            query_tag_vars.get(src).copied()
                        } else {
                            None
                        };

                    let mut new_forged_tag = false;
                    let mut new_tag_eq = false;
                    let mut new_fresh = MacFreshConjunct::NotFresh;
                    if let Some((ref fm, ref ft)) = forged_pair {
                        if is_oracle_call_on_var(&rhs.node, &oracle_var, fm)
                            || matches!(&rhs.node, Expr::Ident(src) if forged_oracle_tag_vars.contains(src))
                        {
                            new_forged_tag = true;
                        }
                        if is_single_forged_tag_check(
                            &rhs.node,
                            &oracle_var,
                            fm,
                            ft,
                            &forged_oracle_tag_vars,
                            &tag_eq_vars,
                        ) {
                            new_tag_eq = true;
                        }
                        let valid_qs: BTreeSet<String> = query_sets
                            .iter()
                            .filter(|(_, tracked)| {
                                !all_queried_ids.is_empty() && all_queried_ids.is_subset(tracked)
                            })
                            .map(|(k, _)| k.clone())
                            .collect();
                        new_fresh = classify_single_fresh_guard(
                            &rhs.node,
                            fm,
                            &query_sets,
                            &valid_qs,
                            &fresh_vars,
                            &incomplete_fresh_vars,
                        );
                    }

                    clear_var(
                        v,
                        &mut query_sets,
                        &mut queried_msg_vars,
                        &mut query_tag_vars,
                        &mut forged_pair,
                        &mut forged_oracle_tag_vars,
                        &mut tag_eq_vars,
                        &mut fresh_vars,
                        &mut incomplete_fresh_vars,
                    );

                    if let Some(qs) = new_qset {
                        query_sets.insert(v.clone(), qs);
                    }
                    if let Some(qid) = new_query_msg {
                        queried_msg_vars.insert(v.clone(), qid);
                    }
                    if let Some(qid) = new_query_tag {
                        query_tag_vars.insert(v.clone(), qid);
                    }
                    if new_forged_tag {
                        forged_oracle_tag_vars.insert(v.clone());
                    }
                    if new_tag_eq {
                        tag_eq_vars.insert(v.clone());
                    }
                    match new_fresh {
                        MacFreshConjunct::Valid => {
                            fresh_vars.insert(v.clone());
                        }
                        MacFreshConjunct::IncompleteSet => {
                            incomplete_fresh_vars.insert(v.clone());
                        }
                        MacFreshConjunct::NotFresh => {}
                    }
                } else {
                    return Err(format!(
                        "MAC reduction `{reduction_name}` has unsupported assignment pattern `{pattern:?}`"
                    ));
                }
            }
            // Opus R2-1: `Stmt::Sample` MUST clear previous provenance of every bound identifier!
            Stmt::Sample { pattern, .. } => {
                let mut bound_vars = Vec::new();
                collect_pattern_idents(pattern, &mut bound_vars);
                for v in &bound_vars {
                    clear_var(
                        v,
                        &mut query_sets,
                        &mut queried_msg_vars,
                        &mut query_tag_vars,
                        &mut forged_pair,
                        &mut forged_oracle_tag_vars,
                        &mut tag_eq_vars,
                        &mut fresh_vars,
                        &mut incomplete_fresh_vars,
                    );
                }
            }
            Stmt::Return(Some(expr)) => {
                let Some((ref fm, ref ft)) = forged_pair else {
                    return Err(format!(
                        "MAC reduction `{reduction_name}` never invokes adversary `{adv_var}` to obtain forgery `(m, t)`"
                    ));
                };
                let valid_qs: BTreeSet<String> = query_sets
                    .iter()
                    .filter(|(_, tracked)| {
                        !all_queried_ids.is_empty() && all_queried_ids.is_subset(tracked)
                    })
                    .map(|(k, _)| k.clone())
                    .collect();

                let mut conjuncts = Vec::new();
                flatten_and_conjuncts(&expr.node, &mut conjuncts);
                let mut checks_tag = false;
                let mut checks_fresh = false;
                for c in conjuncts {
                    if is_single_forged_tag_check(
                        c,
                        &oracle_var,
                        fm,
                        ft,
                        &forged_oracle_tag_vars,
                        &tag_eq_vars,
                    ) {
                        checks_tag = true;
                        continue;
                    }
                    match classify_single_fresh_guard(
                        c,
                        fm,
                        &query_sets,
                        &valid_qs,
                        &fresh_vars,
                        &incomplete_fresh_vars,
                    ) {
                        MacFreshConjunct::Valid => {
                            checks_fresh = true;
                        }
                        MacFreshConjunct::IncompleteSet => {
                            // Query set `Q` exists but omits at least one queried message `m_q`:
                            // leave `checks_fresh = false` so `check_mac_cert_v3` + Lean 4 emit
                            // a concrete `ReplayForger` counterexample!
                        }
                        MacFreshConjunct::NotFresh => {
                            return Err(format!(
                                "MAC reduction `{reduction_name}` return expression contains invalid decision conjunct `{}`",
                                format_expr_compact(c)
                            ));
                        }
                    }
                }
                ret_verified = Some((checks_tag, checks_fresh));
            }
            other => {
                return Err(format!(
                    "unsupported statement in MAC reduction `{reduction_name}`: {other:?}"
                ));
            }
        }
    }

    let Some((checks_tag, checks_fresh)) = ret_verified else {
        return Err(format!(
            "MAC reduction `{reduction_name}` missing return statement"
        ));
    };
    if !checks_tag {
        return Err(format!(
            "MAC reduction `{reduction_name}` must verify forgery tag `t == {oracle_var}(m)` using adversary `{adv_var}` output `(m, t)`"
        ));
    }
    Ok(checks_fresh)
}
