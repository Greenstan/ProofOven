use super::call_eval::{expr_path, mark_params_with_sink, resolve_callable};
use super::stdlib_cache::CallableDef;
use super::stmt_eval::eval_stmts;
use super::types::{
    build_suffix_index, merge_elem_uses, CallableRole, DomainPadTracker, FlowVal,
    FunctionFlowSummary, HofMaskCall, ParamFlow, ParamPolicy,
};
use proofoven_syntax::{Expr, LambdaBody, Spanned, Stmt};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// SCC-ordered monotone fixpoint solver over the call graph (`DS:EXT-GW5-170`).
/// Acyclic call chains of arbitrary depth converge in a single bottom-up pass;
/// recursive SCCs run a worklist loop and fail closed conservatively if a safety
/// budget were ever exhausted (never silently dropping transitive taint/consumption).
pub(super) fn solve_fixpoint(
    defs: &[CallableDef<'_>],
    base: &BTreeMap<String, FunctionFlowSummary>,
    enum_variants: &BTreeSet<String>,
) -> BTreeMap<String, FunctionFlowSummary> {
    let mut summaries: BTreeMap<String, FunctionFlowSummary> = base.clone();
    let mut name_to_idx: BTreeMap<String, usize> = BTreeMap::new();
    for (idx, d) in defs.iter().enumerate() {
        name_to_idx.insert(d.qualified.clone(), idx);
        summaries.insert(
            d.qualified.clone(),
            FunctionFlowSummary {
                qualified: d.qualified.clone(),
                params: d.params.clone(),
                param_flows: vec![ParamFlow::default(); d.params.len()],
                output_is_random: false,
                role: d.role,
                data_param: None,
                is_stdlib: d.is_stdlib,
                return_param_aliases: Vec::new(),
                return_tuple_aliases: Vec::new(),
                hof_mask_calls: Vec::new(),
                exempt_domain_pads: Vec::new(),
                return_hof_sources: BTreeSet::new(),
            },
        );
    }

    let suffix_index = build_suffix_index(summaries.keys().map(String::as_str));
    let n = defs.len();
    let mut callees: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut callers: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (idx, def) in defs.iter().enumerate() {
        let mut called = BTreeSet::new();
        collect_callees_stmts(def.body, &def.scope, &summaries, &suffix_index, &mut called);
        for target_name in called {
            if let Some(&tidx) = name_to_idx.get(&target_name) {
                callees[idx].push(tidx);
                callers[tidx].push(idx);
            }
        }
    }

    // Iterative Tarjan SCC returns SCCs in callee-first topological order.
    let sccs = compute_sccs_callee_first(&callees);
    for scc in sccs {
        if scc.len() == 1 {
            let idx = scc[0];
            let is_self_rec = callees[idx].contains(&idx);
            if !is_self_rec {
                let computed = analyze_callable(&defs[idx], &summaries, &suffix_index, enum_variants);
                summaries.insert(defs[idx].qualified.clone(), computed);
                continue;
            }
        }

        let in_scc: BTreeSet<usize> = scc.iter().copied().collect();
        let mut queue: VecDeque<usize> = scc.iter().copied().collect();
        let mut queued: BTreeSet<usize> = scc.iter().copied().collect();
        let height: usize = scc
            .iter()
            .map(|&i| 1 + defs[i].params.len().saturating_mul(5))
            .sum();
        let budget = height.saturating_mul(16).max(256);
        let mut steps = 0usize;
        let mut converged = true;

        while let Some(idx) = queue.pop_front() {
            queued.remove(&idx);
            if steps >= budget {
                converged = false;
                break;
            }
            steps += 1;
            let def = &defs[idx];
            let mut computed = analyze_callable(def, &summaries, &suffix_index, enum_variants);
            if let Some(prev) = summaries.get(&def.qualified) {
                merge_summary_monotone(&mut computed, prev);
            }
            if summaries.get(&def.qualified) != Some(&computed) {
                summaries.insert(def.qualified.clone(), computed);
                for &caller in &callers[idx] {
                    if in_scc.contains(&caller) && queued.insert(caller) {
                        queue.push_back(caller);
                    }
                }
            }
        }

        // Fail closed conservatively if a recursive SCC ever exceeded its budget.
        if !converged {
            for idx in scc {
                let def = &defs[idx];
                if let Some(sum) = summaries.get_mut(&def.qualified) {
                    sum.output_is_random = true;
                    for pf in &mut sum.param_flows {
                        if pf.policy_override.is_none() {
                            pf.flows_to_output = true;
                            pf.used_in_mask = true;
                            pf.mask_use_count = 2;
                            pf.used_as_nonce = true;
                            pf.nonce_use_count = 2;
                            if pf.mask_sink.is_none() {
                                pf.mask_sink = Some("recursive-scc-overapprox".to_string());
                            }
                            if pf.nonce_sink.is_none() {
                                pf.nonce_sink = Some("recursive-scc-overapprox".to_string());
                            }
                        }
                    }
                }
            }
        }
    }

    summaries
}

fn merge_summary_monotone(computed: &mut FunctionFlowSummary, prev: &FunctionFlowSummary) {
    computed.output_is_random |= prev.output_is_random;
    for (i, pf) in computed.param_flows.iter_mut().enumerate() {
        if let Some(old) = prev.param_flows.get(i) {
            pf.flows_to_output |= old.flows_to_output;
            pf.used_in_mask |= old.used_in_mask;
            pf.used_as_nonce |= old.used_as_nonce;
            pf.mask_use_count = pf.mask_use_count.max(old.mask_use_count);
            pf.nonce_use_count = pf.nonce_use_count.max(old.nonce_use_count);
            merge_elem_uses(&mut pf.mask_elem_uses, &old.mask_elem_uses);
            merge_elem_uses(&mut pf.nonce_elem_uses, &old.nonce_elem_uses);
            if pf.policy_override.is_none() { pf.policy_override = old.policy_override; }
            if pf.mask_sink.is_none() { pf.mask_sink = old.mask_sink.clone(); }
            if pf.nonce_sink.is_none() { pf.nonce_sink = old.nonce_sink.clone(); }
        }
    }
    if computed.data_param.is_none() { computed.data_param = prev.data_param; }
    let mut flat: BTreeSet<usize> = computed.return_param_aliases.iter().copied().collect();
    flat.extend(prev.return_param_aliases.iter().copied());
    computed.return_param_aliases = flat.into_iter().collect();
    if computed.return_tuple_aliases.len() < prev.return_tuple_aliases.len() {
        computed.return_tuple_aliases.resize_with(prev.return_tuple_aliases.len(), Vec::new);
    }
    for (d, s) in computed.return_tuple_aliases.iter_mut().zip(prev.return_tuple_aliases.iter()) {
        let mut set: BTreeSet<usize> = d.iter().copied().collect();
        set.extend(s.iter().copied());
        *d = set.into_iter().collect();
    }
    let mut hof_map: BTreeMap<(usize, usize, usize), (u8, String)> = BTreeMap::new();
    for hc in computed.hof_mask_calls.iter().chain(prev.hof_mask_calls.iter()) {
        let key = (hc.fn_param, hc.val_param, hc.arg_index);
        if let Some(entry) = hof_map.get_mut(&key) {
            entry.0 = entry.0.max(hc.use_count);
        } else {
            hof_map.insert(key, (hc.use_count, hc.sink.clone()));
        }
    }
    computed.hof_mask_calls = hof_map
        .into_iter()
        .map(|((fn_param, val_param, arg_index), (use_count, sink))| HofMaskCall {
            fn_param,
            val_param,
            arg_index,
            use_count,
            sink,
        })
        .collect();
    let mut pad_set: BTreeSet<(usize, String, String)> =
        computed.exempt_domain_pads.iter().cloned().collect();
    pad_set.extend(prev.exempt_domain_pads.iter().cloned());
    computed.exempt_domain_pads = pad_set.into_iter().collect();
    computed
        .return_hof_sources
        .extend(prev.return_hof_sources.iter().copied());
}

/// Iterative Tarjan SCC algorithm returning components in callee-first topological order.
fn compute_sccs_callee_first(adj: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let n = adj.len();
    let mut index = 0usize;
    let mut indices: Vec<Option<usize>> = vec![None; n];
    let mut lowlink: Vec<usize> = vec![0; n];
    let mut on_stack: Vec<bool> = vec![false; n];
    let mut tarjan_stack: Vec<usize> = Vec::new();
    let mut call_stack: Vec<(usize, usize)> = Vec::new();
    let mut sccs: Vec<Vec<usize>> = Vec::new();

    for start in 0..n {
        if indices[start].is_some() {
            continue;
        }
        indices[start] = Some(index);
        lowlink[start] = index;
        index += 1;
        tarjan_stack.push(start);
        on_stack[start] = true;
        call_stack.push((start, 0));

        while let Some((v, next_e)) = call_stack.last_mut() {
            let v_val = *v;
            if *next_e < adj[v_val].len() {
                let w = adj[v_val][*next_e];
                *next_e += 1;
                if indices[w].is_none() {
                    indices[w] = Some(index);
                    lowlink[w] = index;
                    index += 1;
                    tarjan_stack.push(w);
                    on_stack[w] = true;
                    call_stack.push((w, 0));
                } else if on_stack[w] {
                    if let Some(wi) = indices[w] {
                        lowlink[v_val] = lowlink[v_val].min(wi);
                    }
                }
            } else {
                call_stack.pop();
                if let Some(&(parent, _)) = call_stack.last() {
                    lowlink[parent] = lowlink[parent].min(lowlink[v_val]);
                }
                if indices[v_val] == Some(lowlink[v_val]) {
                    let mut comp = Vec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w] = false;
                        comp.push(w);
                        if w == v_val {
                            break;
                        }
                    }
                    sccs.push(comp);
                }
            }
        }
    }
    sccs
}

fn collect_callees_stmts(
    stmts: &[Spanned<Stmt>],
    scope: &[String],
    sums: &BTreeMap<String, FunctionFlowSummary>,
    suffix_index: &BTreeMap<String, Option<String>>,
    out: &mut BTreeSet<String>,
) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { value, .. } => {
                collect_callees_expr(&value.node, scope, sums, suffix_index, out)
            }
            Stmt::Sample { dist, .. } => {
                collect_callees_expr(&dist.node, scope, sums, suffix_index, out)
            }
            Stmt::Recv { source, .. } => {
                collect_callees_expr(&source.node, scope, sums, suffix_index, out)
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                collect_callees_expr(&cond.node, scope, sums, suffix_index, out)
            }
            Stmt::Print(xs) | Stmt::Log(xs) => {
                for x in xs {
                    collect_callees_expr(&x.node, scope, sums, suffix_index, out);
                }
            }
            Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) | Stmt::StepRound { round: e } => {
                collect_callees_expr(&e.node, scope, sums, suffix_index, out)
            }
            Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
                collect_callees_expr(&msg.node, scope, sums, suffix_index, out)
            }
            Stmt::Leak(args) | Stmt::Plot { args } => {
                for a in args {
                    collect_callees_expr(&a.value.node, scope, sums, suffix_index, out);
                }
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                collect_callees_expr(&e.node, scope, sums, suffix_index, out)
            }
            Stmt::For { iter, body, .. } => {
                collect_callees_expr(&iter.node, scope, sums, suffix_index, out);
                collect_callees_stmts(body, scope, sums, suffix_index, out);
            }
            Stmt::While {
                cond,
                expected_iters,
                body,
            } => {
                collect_callees_expr(&cond.node, scope, sums, suffix_index, out);
                if let Some(it) = expected_iters {
                    collect_callees_expr(&it.node, scope, sums, suffix_index, out);
                }
                collect_callees_stmts(body, scope, sums, suffix_index, out);
            }
            Stmt::Loop { body } => collect_callees_stmts(body, scope, sums, suffix_index, out),
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                collect_callees_expr(&cond.node, scope, sums, suffix_index, out);
                collect_callees_stmts(then_branch, scope, sums, suffix_index, out);
                if let Some(eb) = else_branch {
                    collect_callees_stmts(eb, scope, sums, suffix_index, out);
                }
            }
            Stmt::Match { scrutinee, arms } => {
                collect_callees_expr(&scrutinee.node, scope, sums, suffix_index, out);
                for (_, b) in arms {
                    collect_callees_stmts(b, scope, sums, suffix_index, out);
                }
            }
            Stmt::Time { expr, iters, .. } => {
                collect_callees_expr(&expr.node, scope, sums, suffix_index, out);
                if let Some(it) = iters {
                    collect_callees_expr(&it.node, scope, sums, suffix_index, out);
                }
            }
            Stmt::BigO { target, vary } => {
                collect_callees_expr(&target.node, scope, sums, suffix_index, out);
                for (_, e) in vary {
                    collect_callees_expr(&e.node, scope, sums, suffix_index, out);
                }
            }
            _ => {}
        }
    }
}

fn collect_callees_expr(
    expr: &Expr,
    scope: &[String],
    sums: &BTreeMap<String, FunctionFlowSummary>,
    suffix_index: &BTreeMap<String, Option<String>>,
    out: &mut BTreeSet<String>,
) {
    match expr {
        Expr::Call {
            callee,
            using,
            args,
        } => {
            if let Some(path) = expr_path(&callee.node) {
                if let Some(name) = resolve_callable(&path, scope, sums, suffix_index) {
                    out.insert(name);
                }
            } else {
                collect_callees_expr(&callee.node, scope, sums, suffix_index, out);
            }
            for (_, e) in using {
                collect_callees_expr(&e.node, scope, sums, suffix_index, out);
            }
            for a in args {
                collect_callees_expr(&a.value.node, scope, sums, suffix_index, out);
            }
        }
        Expr::Unary { expr: inner, .. }
        | Expr::InlineSample(inner)
        | Expr::Card(inner)
        | Expr::Prob(inner)
        | Expr::Field { base: inner, .. } => {
            collect_callees_expr(&inner.node, scope, sums, suffix_index, out)
        }
        Expr::Binary { lhs, rhs, .. }
        | Expr::Index {
            base: lhs,
            index: rhs,
        }
        | Expr::Range {
            start: lhs,
            end: rhs,
            ..
        } => {
            collect_callees_expr(&lhs.node, scope, sums, suffix_index, out);
            collect_callees_expr(&rhs.node, scope, sums, suffix_index, out);
        }
        Expr::Slice { base, start, end, .. } => {
            collect_callees_expr(&base.node, scope, sums, suffix_index, out);
            if let Some(s) = start {
                collect_callees_expr(&s.node, scope, sums, suffix_index, out);
            }
            if let Some(e) = end {
                collect_callees_expr(&e.node, scope, sums, suffix_index, out);
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_callees_expr(&x.node, scope, sums, suffix_index, out);
            }
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                collect_callees_expr(&k.node, scope, sums, suffix_index, out);
                collect_callees_expr(&v.node, scope, sums, suffix_index, out);
            }
        }
        Expr::ListComp { elem, iter, filter, .. } | Expr::SetComp { elem, iter, filter, .. } => {
            collect_callees_expr(&iter.node, scope, sums, suffix_index, out);
            collect_callees_expr(&elem.node, scope, sums, suffix_index, out);
            if let Some(f) = filter {
                collect_callees_expr(&f.node, scope, sums, suffix_index, out);
            }
        }
        Expr::Lambda { body: LambdaBody::Expr(e), .. } => {
            collect_callees_expr(&e.node, scope, sums, suffix_index, out)
        }
        Expr::Lambda { body: LambdaBody::Block(stmts), .. } => {
            collect_callees_stmts(stmts, scope, sums, suffix_index, out)
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            collect_callees_expr(&cond.node, scope, sums, suffix_index, out);
            collect_callees_expr(&then_expr.node, scope, sums, suffix_index, out);
            collect_callees_expr(&else_expr.node, scope, sums, suffix_index, out);
        }
        _ => {}
    }
}

fn analyze_callable(
    def: &CallableDef<'_>,
    summaries: &BTreeMap<String, FunctionFlowSummary>,
    suffix_index: &BTreeMap<String, Option<String>>,
    enum_variants: &BTreeSet<String>,
) -> FunctionFlowSummary {
    let mut env: BTreeMap<String, FlowVal> = BTreeMap::new();
    for (i, p) in def.params.iter().enumerate() {
        env.insert(p.clone(), FlowVal::from_param(i));
    }
    let mut param_flows = vec![ParamFlow::default(); def.params.len()];
    let mut pads = DomainPadTracker::default();
    let mut output = FlowVal::default();
    eval_stmts(
        def.body,
        &mut env,
        &mut param_flows,
        &mut pads,
        &mut output,
        &def.scope,
        summaries,
        suffix_index,
        enum_variants,
    );
    // Finalize deferred constant-XOR pads: keep exempt only if domain-separated,
    // consumed exactly once by cryptographic hash/MAC/KDF/PRF primitives, not invalidated,
    // and none of its source params already had a raw mask use.
    let pad_entries: Vec<_> = pads.entries.values().cloned().collect();
    let mut pad_exempt: Vec<bool> = pad_entries
        .iter()
        .map(|pad| {
            pad.invalid_uses == 0
                && pad.crypto_uses == 1
                && pad.params.iter().all(|p| {
                    !pads.conflict_params.contains(p)
                        && !param_flows.get(*p).is_some_and(|pf| pf.used_in_mask)
                })
        })
        .collect();
    // Propagate non-exemption symmetrically across pads sharing a parameter so
    // classification does not depend on BTreeMap iteration order.
    let mut changed = true;
    while changed {
        changed = false;
        let mut tainted: BTreeSet<usize> = BTreeSet::new();
        for (pad, &ex) in pad_entries.iter().zip(&pad_exempt) {
            if !ex {
                tainted.extend(pad.params.iter().copied());
            }
        }
        for (pad, ex) in pad_entries.iter().zip(&mut pad_exempt) {
            if *ex && pad.params.iter().any(|p| tainted.contains(p)) {
                *ex = false;
                changed = true;
            }
        }
    }
    let mut exempt_domain_pads_set: BTreeSet<(usize, String, String)> = BTreeSet::new();
    for (pad, &exempt) in pad_entries.iter().zip(&pad_exempt) {
        if exempt {
            for &p in &pad.params {
                exempt_domain_pads_set.insert((p, pad.const_key.clone(), pad.sink.clone()));
            }
        } else {
            let dummy = FlowVal {
                mask_params: pad.params.clone(),
                ..FlowVal::default()
            };
            let reps = pad
                .crypto_uses
                .saturating_add(pad.invalid_uses)
                .max(1)
                .min(2);
            for _ in 0..reps {
                mark_params_with_sink(
                    &dummy,
                    &mut param_flows,
                    &mut pads,
                    true,
                    false,
                    Some(&pad.sink),
                );
            }
        }
    }
    let exempt_domain_pads: Vec<(usize, String, String)> =
        exempt_domain_pads_set.into_iter().collect();
    for (i, pf) in param_flows.iter_mut().enumerate() {
        pf.flows_to_output |= output.params.contains(&i);
    }
    let mut data_param = None;
    if let Some((owner, method)) = def.qualified.rsplit_once('.') {
        let owner_short = owner.rsplit('.').next().unwrap_or(owner);
        if let Some(spec) = crate::stdlib_api::lookup_arg_order(&format!("{owner_short}.{method}"))
        {
            for (idx, pname) in spec.params.iter().enumerate() {
                if let Some(pf) = param_flows.get_mut(idx) {
                    if matches!(*pname, "nonce" | "iv" | "rand" | "randomness") {
                        pf.used_as_nonce = true;
                        pf.nonce_use_count = pf.nonce_use_count.max(1);
                        if pf.nonce_sink.is_none() {
                            pf.nonce_sink = Some(format!("{owner_short}.{method}"));
                        }
                    }
                    if matches!(*pname, "data" | "pt" | "ct" | "msg" | "m")
                        && matches!(def.role, CallableRole::Encrypt | CallableRole::Decrypt)
                    {
                        data_param.get_or_insert(idx);
                    }
                }
            }
        }
    }
    for (role, names) in &def.role_overrides {
        for name in names {
            let Some(idx) = def.params.iter().position(|p| p == name) else {
                continue;
            };
            match role.as_str() {
                "pad" => {
                    if let Some(pf) = param_flows.get_mut(idx) {
                        pf.policy_override = Some(ParamPolicy::OneTimeMask);
                        pf.used_in_mask = true;
                        pf.mask_use_count = pf.mask_use_count.max(1);
                        if pf.mask_sink.is_none() {
                            pf.mask_sink = Some("@roles(pad)".to_string());
                        }
                    }
                }
                "key" => {
                    if let Some(pf) = param_flows.get_mut(idx) {
                        pf.policy_override = Some(ParamPolicy::Reusable);
                    }
                }
                "nonce" | "iv" => {
                    if let Some(pf) = param_flows.get_mut(idx) {
                        pf.policy_override = Some(ParamPolicy::UniqueNonce);
                        pf.used_as_nonce = true;
                        pf.nonce_use_count = pf.nonce_use_count.max(1);
                        if pf.nonce_sink.is_none() {
                            pf.nonce_sink = Some(format!("@roles({role})"));
                        }
                    }
                }
                "msg" | "ct" => {
                    data_param.get_or_insert(idx);
                }
                _ => {}
            }
        }
    }
    FunctionFlowSummary {
        qualified: def.qualified.clone(),
        params: def.params.clone(),
        param_flows,
        output_is_random: output.random,
        role: def.role,
        data_param,
        is_stdlib: def.is_stdlib,
        return_param_aliases: output.alias_params.into_iter().collect(),
        return_tuple_aliases: output
            .tuple_alias_params
            .into_iter()
            .map(|s| s.into_iter().collect())
            .collect(),
        hof_mask_calls: pads
            .hof_calls
            .into_iter()
            .map(|((fn_param, val_param, arg_index), (use_count, sink))| HofMaskCall {
                fn_param,
                val_param,
                arg_index,
                use_count,
                sink,
            })
            .collect(),
        exempt_domain_pads,
        return_hof_sources: output.hof_sources,
    }
}
