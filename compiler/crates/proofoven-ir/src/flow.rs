//! Reusable interprocedural value-flow summaries over ProofOven ASTs.
//!
//! The first consumer is the deterministic-encryption check (Spec 16 SC-04): whether
//! sampled randomness or a nonce parameter actually reaches the returned ciphertext.
//! Summaries are per-callable and per-parameter so Spec 18 Phase 3 can extend the same
//! fixpoint to one-time-mask / unique-nonce / reusable parameter policies.
//!
//! Scope of the fixpoint:
//! - every `fn` and `scheme` method in the compilation unit (including nested modules),
//! - the embedded Layer-1 self-hosted `.oven` stdlib bodies,
//! - resolved stdlib primitive calls (randomness from `ViewTrait::RandomizedApi`),
//! - runtime sampling builtins and `<-$` statements.

use crate::primitives::{lookup_primitive_or_alias, ViewTrait};
use crate::stdlib_api;
use proofoven_syntax::{
    BinOp, CallArg, Expr, LambdaBody, Pattern, SourceFile, Span, Spanned, Stmt, TopDecl,
};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

/// Extensible freshness-policy lattice per parameter (Spec 18 Phase 3 hook).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ParamPolicy {
    Reusable,
    UniqueNonce,
    OneTimeMask,
}

/// Flow facts for one callable parameter.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ParamFlow {
    /// May the parameter's value flow into the callable's returned/output value?
    pub flows_to_output: bool,
    /// Is the parameter consumed as one side of a mask (`xor`/`xor_bytes`/additive mask)?
    pub used_in_mask: bool,
    /// Is the parameter consumed in a resolved nonce/IV slot (or a callee nonce parameter)?
    pub used_as_nonce: bool,
}

impl ParamFlow {
    /// Conservative policy projection used by future freshness checks (Spec 18).
    pub fn policy(&self) -> ParamPolicy {
        if self.used_in_mask {
            ParamPolicy::OneTimeMask
        } else if self.used_as_nonce {
            ParamPolicy::UniqueNonce
        } else {
            ParamPolicy::Reusable
        }
    }
}

/// Per-callable value-flow summary.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct FunctionFlowSummary {
    pub qualified: String,
    pub params: Vec<String>,
    /// Aligned with `params`.
    pub param_flows: Vec<ParamFlow>,
    /// Does newly sampled randomness (or a resolved randomized primitive call) flow
    /// into the returned/output value?
    pub output_is_random: bool,
}

impl FunctionFlowSummary {
    pub fn param(&self, name: &str) -> Option<&ParamFlow> {
        let idx = self.params.iter().position(|p| p == name)?;
        self.param_flows.get(idx)
    }
}

/// Result of analyzing a compilation unit plus the embedded self-hosted stdlib.
#[derive(Debug, Clone, Default)]
pub struct ProgramFlowAnalysis {
    summaries: BTreeMap<String, FunctionFlowSummary>,
}

impl ProgramFlowAnalysis {
    pub fn new(ast: &SourceFile) -> Self {
        let defs = collect_defs(ast);
        let summaries = solve_fixpoint(&defs);
        Self { summaries }
    }

    pub fn summary_for(&self, qualified: &str) -> Option<&FunctionFlowSummary> {
        self.summaries.get(qualified)
    }

    pub fn summaries(&self) -> &BTreeMap<String, FunctionFlowSummary> {
        &self.summaries
    }

    /// Resolve a method summary by its qualified scheme name + method name.
    pub fn method_summary(&self, scheme_qualified: &str, method: &str) -> Option<&FunctionFlowSummary> {
        self.summaries
            .get(&format!("{scheme_qualified}.{method}"))
            .or_else(|| {
                let suffix = format!(".{scheme_qualified}.{method}");
                let mut matches = self.summaries.iter().filter(|(k, _)| k.ends_with(&suffix));
                let (_, first) = matches.next()?;
                if matches.next().is_some() {
                    return None;
                }
                Some(first)
            })
    }
}

const RANDOM_BUILTINS: &[&str] = &[
    "uniform",
    "bernoulli",
    "cbd",
    "discrete_gauss",
    "discrete_gaussian",
    "sample_gaussian",
    "laplace",
    "choose",
    "__l0_rand_bytes",
    "random_bytes",
    "rand_bytes",
    "rand_int",
    "rand_bits",
    "rand_scalar",
    "rand_range",
    "random",
    "sample",
    "coin",
    "flip",
];

const RANDOM_NAMESPACES: &[&str] = &["rand", "random", "prob", "dist"];

const EMBEDDED_STDLIB_SOURCES: &[&str] = &[
    include_str!("../../proofoven-eval/stdlib/hmac_sha256.oven"),
    include_str!("../../proofoven-eval/stdlib/aes_modes.oven"),
    include_str!("../../proofoven-eval/stdlib/shamir.oven"),
    include_str!("../../proofoven-eval/stdlib/elgamal.oven"),
    include_str!("../../proofoven-eval/stdlib/rabin_gm_paillier.oven"),
    include_str!("../../proofoven-eval/stdlib/rsa_padding.oven"),
    include_str!("../../proofoven-eval/stdlib/frontier_modes.oven"),
    include_str!("../../proofoven-eval/stdlib/protocols.oven"),
    include_str!("../../proofoven-eval/stdlib/frontier_advanced.oven"),
    include_str!("../../proofoven-eval/stdlib/zk_and_helpers.oven"),
    include_str!("../../proofoven-eval/stdlib/classical.oven"),
    include_str!("../../proofoven-eval/stdlib/legacy_modes.oven"),
    include_str!("../../proofoven-eval/stdlib/pq_tlp.oven"),
];

fn embedded_stdlib_asts() -> &'static [SourceFile] {
    static ASTS: OnceLock<Vec<SourceFile>> = OnceLock::new();
    ASTS.get_or_init(|| {
        EMBEDDED_STDLIB_SOURCES
            .iter()
            .filter_map(|src| proofoven_syntax::parse(src).ok())
            .collect()
    })
}

struct CallableDef<'a> {
    qualified: String,
    scope: Vec<String>,
    params: Vec<String>,
    body: &'a [Spanned<Stmt>],
}

fn collect_defs<'a>(ast: &'a SourceFile) -> Vec<CallableDef<'a>> {
    let mut by_name: BTreeMap<String, CallableDef<'a>> = BTreeMap::new();
    for embedded in embedded_stdlib_asts() {
        collect_decl_defs(&embedded.items, &[], &mut by_name);
    }
    collect_decl_defs(&ast.items, &[], &mut by_name);
    by_name.into_values().collect()
}

fn collect_decl_defs<'a>(
    items: &'a [Spanned<TopDecl>],
    prefix: &[String],
    out: &mut BTreeMap<String, CallableDef<'a>>,
) {
    for item in items {
        match &item.node {
            TopDecl::Fn {
                name, params, body, ..
            } => {
                let qualified = if prefix.is_empty() {
                    name.clone()
                } else {
                    format!("{}.{name}", prefix.join("."))
                };
                let params_vec = params.iter().map(|p| p.name.clone()).collect();
                out.insert(
                    qualified.clone(),
                    CallableDef {
                        qualified,
                        scope: prefix.to_vec(),
                        params: params_vec,
                        body: body.as_slice(),
                    },
                );
            }
            TopDecl::Module { name, body, .. }
            | TopDecl::Scheme { name, body, .. }
            | TopDecl::Algebra { name, body, .. } => {
                let mut child = prefix.to_vec();
                child.push(name.clone());
                collect_decl_defs(body, &child, out);
            }
            _ => {}
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct FlowVal {
    random: bool,
    params: BTreeSet<usize>,
}

impl FlowVal {
    fn union(&self, other: &FlowVal) -> FlowVal {
        FlowVal {
            random: self.random || other.random,
            params: self
                .params
                .union(&other.params)
                .copied()
                .collect::<BTreeSet<_>>(),
        }
    }
    fn union_assign(&mut self, other: &FlowVal) {
        self.random |= other.random;
        self.params.extend(other.params.iter().copied());
    }
    fn from_param(idx: usize) -> Self {
        let mut params = BTreeSet::new();
        params.insert(idx);
        FlowVal {
            random: false,
            params,
        }
    }
}

fn solve_fixpoint(defs: &[CallableDef<'_>]) -> BTreeMap<String, FunctionFlowSummary> {
    let mut summaries: BTreeMap<String, FunctionFlowSummary> = defs
        .iter()
        .map(|d| {
            (
                d.qualified.clone(),
                FunctionFlowSummary {
                    qualified: d.qualified.clone(),
                    params: d.params.clone(),
                    param_flows: vec![ParamFlow::default(); d.params.len()],
                    output_is_random: false,
                },
            )
        })
        .collect();

    // Monotone boolean dataflow over the call graph (recursion / mutual recursion converge).
    for _ in 0..64 {
        let names: Vec<String> = summaries.keys().cloned().collect();
        let mut next = summaries.clone();
        let mut changed = false;
        for def in defs {
            let mut computed = analyze_callable(def, &summaries, &names);
            // Keep the summary monotone across iterations.
            if let Some(prev) = next.get(&def.qualified) {
                computed.output_is_random |= prev.output_is_random;
                for (i, pf) in computed.param_flows.iter_mut().enumerate() {
                    if let Some(old) = prev.param_flows.get(i) {
                        pf.flows_to_output |= old.flows_to_output;
                        pf.used_in_mask |= old.used_in_mask;
                        pf.used_as_nonce |= old.used_as_nonce;
                    }
                }
            }
            if next.get(&def.qualified) != Some(&computed) {
                next.insert(def.qualified.clone(), computed);
                changed = true;
            }
        }
        summaries = next;
        if !changed {
            break;
        }
    }
    summaries
}

fn analyze_callable(
    def: &CallableDef<'_>,
    summaries: &BTreeMap<String, FunctionFlowSummary>,
    names: &[String],
) -> FunctionFlowSummary {
    let mut env: BTreeMap<String, FlowVal> = BTreeMap::new();
    for (i, p) in def.params.iter().enumerate() {
        env.insert(p.clone(), FlowVal::from_param(i));
    }
    let mut param_flows = vec![ParamFlow::default(); def.params.len()];
    let mut output = FlowVal::default();
    eval_stmts(
        def.body,
        &mut env,
        &mut param_flows,
        &mut output,
        &def.scope,
        summaries,
        names,
    );
    for (i, pf) in param_flows.iter_mut().enumerate() {
        pf.flows_to_output |= output.params.contains(&i);
    }
    FunctionFlowSummary {
        qualified: def.qualified.clone(),
        params: def.params.clone(),
        param_flows,
        output_is_random: output.random,
    }
}

#[allow(clippy::too_many_arguments)]
fn eval_stmts(
    stmts: &[Spanned<Stmt>],
    env: &mut BTreeMap<String, FlowVal>,
    param_flows: &mut [ParamFlow],
    output: &mut FlowVal,
    scope: &[String],
    summaries: &BTreeMap<String, FunctionFlowSummary>,
    names: &[String],
) {
    for s in stmts {
        eval_stmt(&s.node, s.span, env, param_flows, output, scope, summaries, names);
    }
}

fn bind_pattern(pat: &Pattern, val: &FlowVal, env: &mut BTreeMap<String, FlowVal>) {
    match pat {
        Pattern::Ident(name) if name != "_" => {
            env.insert(name.clone(), val.clone());
        }
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                bind_pattern(p, val, env);
            }
        }
        Pattern::Index { base, .. } | Pattern::Field { base, .. } => {
            // Assignment mutates a container; conservatively taint the base binding.
            if let Some(prev) = env.get(base).cloned() {
                env.insert(base.clone(), prev.union(val));
            } else {
                env.insert(base.clone(), val.clone());
            }
        }
        _ => {}
    }
}

fn merge_envs(
    a: &BTreeMap<String, FlowVal>,
    b: &BTreeMap<String, FlowVal>,
) -> BTreeMap<String, FlowVal> {
    let mut out = a.clone();
    for (k, vb) in b {
        out.entry(k.clone())
            .and_modify(|va| va.union_assign(vb))
            .or_insert_with(|| vb.clone());
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn eval_stmt(
    stmt: &Stmt,
    span: Span,
    env: &mut BTreeMap<String, FlowVal>,
    param_flows: &mut [ParamFlow],
    output: &mut FlowVal,
    scope: &[String],
    summaries: &BTreeMap<String, FunctionFlowSummary>,
    names: &[String],
) {
    match stmt {
        Stmt::Assign { pattern, value, .. } => {
            let val = eval_expr(&value.node, env, param_flows, scope, summaries, names);
            bind_pattern(pattern, &val, env);
        }
        Stmt::Sample { pattern, dist } => {
            let mut val = eval_expr(&dist.node, env, param_flows, scope, summaries, names);
            val.random = true;
            bind_pattern(pattern, &val, env);
        }
        Stmt::Recv { pattern, source, .. } => {
            let val = eval_expr(&source.node, env, param_flows, scope, summaries, names);
            bind_pattern(pattern, &val, env);
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            let _ = eval_expr(&cond.node, env, param_flows, scope, summaries, names);
        }
        Stmt::Print(xs) | Stmt::Log(xs) => {
            for x in xs {
                let _ = eval_expr(&x.node, env, param_flows, scope, summaries, names);
            }
        }
        Stmt::Output(e) | Stmt::Yield(e) => {
            let v = eval_expr(&e.node, env, param_flows, scope, summaries, names);
            output.union_assign(&v);
        }
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            let _ = eval_expr(&msg.node, env, param_flows, scope, summaries, names);
        }
        Stmt::Leak(args) | Stmt::Plot { args } => {
            for a in args {
                let _ = eval_expr(&a.value.node, env, param_flows, scope, summaries, names);
            }
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
            let v = eval_expr(&e.node, env, param_flows, scope, summaries, names);
            output.union_assign(&v);
        }
        Stmt::For {
            var, iter, body, ..
        } => {
            let it = eval_expr(&iter.node, env, param_flows, scope, summaries, names);
            bind_pattern(var, &it, env);
            for _ in 0..2 {
                eval_stmts(body, env, param_flows, output, scope, summaries, names);
            }
        }
        Stmt::While {
            cond,
            expected_iters,
            body,
        } => {
            let _ = eval_expr(&cond.node, env, param_flows, scope, summaries, names);
            if let Some(it) = expected_iters {
                let _ = eval_expr(&it.node, env, param_flows, scope, summaries, names);
            }
            for _ in 0..2 {
                eval_stmts(body, env, param_flows, output, scope, summaries, names);
            }
        }
        Stmt::Loop { body } => {
            for _ in 0..2 {
                eval_stmts(body, env, param_flows, output, scope, summaries, names);
            }
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let _ = eval_expr(&cond.node, env, param_flows, scope, summaries, names);
            let mut then_env = env.clone();
            eval_stmts(
                then_branch,
                &mut then_env,
                param_flows,
                output,
                scope,
                summaries,
                names,
            );
            let mut else_env = env.clone();
            if let Some(eb) = else_branch {
                eval_stmts(
                    eb,
                    &mut else_env,
                    param_flows,
                    output,
                    scope,
                    summaries,
                    names,
                );
            }
            *env = merge_envs(&then_env, &else_env);
        }
        Stmt::Match { scrutinee, arms } => {
            let _ = eval_expr(&scrutinee.node, env, param_flows, scope, summaries, names);
            let mut merged: Option<BTreeMap<String, FlowVal>> = None;
            for (pat, body) in arms {
                let mut arm_env = env.clone();
                bind_pattern(pat, &FlowVal::default(), &mut arm_env);
                eval_stmts(
                    body,
                    &mut arm_env,
                    param_flows,
                    output,
                    scope,
                    summaries,
                    names,
                );
                merged = Some(match merged {
                    Some(prev) => merge_envs(&prev, &arm_env),
                    None => arm_env,
                });
            }
            if let Some(m) = merged {
                *env = merge_envs(env, &m);
            }
        }
        Stmt::Expr(e) | Stmt::StepRound { round: e } => {
            let _ = eval_expr(&e.node, env, param_flows, scope, summaries, names);
        }
        Stmt::Time { expr, iters, .. } => {
            let _ = eval_expr(&expr.node, env, param_flows, scope, summaries, names);
            if let Some(it) = iters {
                let _ = eval_expr(&it.node, env, param_flows, scope, summaries, names);
            }
        }
        Stmt::BigO { target, vary } => {
            let _ = eval_expr(&target.node, env, param_flows, scope, summaries, names);
            for (_, e) in vary {
                let _ = eval_expr(&e.node, env, param_flows, scope, summaries, names);
            }
        }
        _ => {
            let _ = span;
        }
    }
}

fn expr_path(expr: &Expr) -> Option<Vec<String>> {
    match expr {
        Expr::Ident(s) => Some(vec![s.clone()]),
        Expr::Field { base, field } => {
            let mut p = expr_path(&base.node)?;
            p.push(field.clone());
            Some(p)
        }
        _ => None,
    }
}

fn resolve_callable(
    path: &[String],
    scope: &[String],
    sums: &BTreeMap<String, FunctionFlowSummary>,
    names: &[String],
) -> Option<String> {
    if path.is_empty() {
        return None;
    }
    if path.len() == 1 {
        let leaf = &path[0];
        // Search current scope and ancestors for sibling / nested functions.
        for depth in (0..=scope.len()).rev() {
            let cand = if depth == 0 {
                leaf.clone()
            } else {
                format!("{}.{leaf}", scope[..depth].join("."))
            };
            if sums.contains_key(&cand) {
                return Some(cand);
            }
        }
        // Unique bare-name fallback (e.g. stdlib helper or unique top-level fn).
        let mut matches = names.iter().filter(|n| {
            n.as_str() == leaf || n.rsplit('.').next() == Some(leaf.as_str())
        });
        let first = matches.next()?.clone();
        if matches.next().is_some() {
            return None;
        }
        return Some(first);
    }
    let joined = path.join(".");
    if sums.contains_key(&joined) {
        return Some(joined);
    }
    for depth in (0..=scope.len()).rev() {
        let cand = if depth == 0 {
            joined.clone()
        } else {
            format!("{}.{joined}", scope[..depth].join("."))
        };
        if sums.contains_key(&cand) {
            return Some(cand);
        }
    }
    let suffix = format!(".{joined}");
    let mut matches = names.iter().filter(|n| n.ends_with(&suffix));
    let first = matches.next()?.clone();
    if matches.next().is_some() {
        return None;
    }
    Some(first)
}

fn mark_params(
    val: &FlowVal,
    param_flows: &mut [ParamFlow],
    mask: bool,
    nonce: bool,
) {
    for &pidx in &val.params {
        if let Some(pf) = param_flows.get_mut(pidx) {
            pf.used_in_mask |= mask;
            pf.used_as_nonce |= nonce;
        }
    }
}

fn is_nonce_slot_name(name: &str) -> bool {
    matches!(name, "nonce" | "iv" | "rand" | "randomness")
}

fn is_mask_builtin(path: &[String]) -> bool {
    path.last()
        .is_some_and(|s| matches!(s.as_str(), "xor_bytes" | "xor"))
}

fn is_random_builtin(path: &[String]) -> bool {
    if path.is_empty() {
        return false;
    }
    let leaf = path.last().map(String::as_str).unwrap_or("");
    if !RANDOM_BUILTINS.contains(&leaf) {
        return false;
    }
    if path.len() == 1 {
        return true;
    }
    let owner = path[path.len() - 2].as_str();
    RANDOM_NAMESPACES.contains(&owner)
}

fn eval_call(
    path: &[String],
    args: &[CallArg],
    env: &BTreeMap<String, FlowVal>,
    param_flows: &mut [ParamFlow],
    scope: &[String],
    summaries: &BTreeMap<String, FunctionFlowSummary>,
    names: &[String],
) -> FlowVal {
    let arg_vals: Vec<FlowVal> = args
        .iter()
        .map(|a| eval_expr(&a.value.node, env, param_flows, scope, summaries, names))
        .collect();

    // Mark direct mask usage by runtime xor helpers.
    if is_mask_builtin(path) {
        for v in &arg_vals {
            mark_params(v, param_flows, true, false);
        }
    }

    // 1. User or self-hosted callable summary.
    if let Some(callee_name) = resolve_callable(path, scope, summaries, names) {
        if let Some(sum) = summaries.get(&callee_name) {
            let mut out = FlowVal {
                random: sum.output_is_random,
                params: BTreeSet::new(),
            };
            for (j, av) in arg_vals.iter().enumerate() {
                let pf = sum.param_flows.get(j).cloned().unwrap_or_default();
                // Callee parameter usage propagates back to caller parameters.
                mark_params(av, param_flows, pf.used_in_mask, pf.used_as_nonce);
                if pf.flows_to_output {
                    out.union_assign(av);
                }
                if av.random && pf.flows_to_output {
                    out.random = true;
                }
            }
            // If a local function returns a sampled/random value without parameter
            // dependency, `sum.output_is_random` already set `out.random`.
            return out;
        }
    }

    // 2. Resolved stdlib primitive call.
    if path.len() >= 2 {
        let owner = path[..path.len() - 1].join(".");
        let method = path.last().map(String::as_str).unwrap_or("");
        if let Some(info) = lookup_primitive_or_alias(&owner) {
            let randomized = info.views.contains(&ViewTrait::RandomizedApi);
            // Use the Step-8b canonical argument names when available.
            let spec = stdlib_api::lookup_arg_order(&format!("{}.{}", info.name, method))
                .or_else(|| stdlib_api::lookup_arg_order(&format!("{}.{}", owner, method)));
            let spec_params = spec.map(|s| s.params);
            for (j, av) in arg_vals.iter().enumerate() {
                let arg_name = args
                    .get(j)
                    .and_then(|a| a.name.as_deref())
                    .or_else(|| spec_params.and_then(|p| p.get(j).copied()));
                if arg_name.is_some_and(is_nonce_slot_name) {
                    mark_params(av, param_flows, false, true);
                }
            }
            let mut out = FlowVal {
                random: randomized,
                params: BTreeSet::new(),
            };
            for av in &arg_vals {
                out.union_assign(av);
            }
            return out;
        }
    }

    // 3. Runtime sampling builtin (bare or distribution namespace only).
    if is_random_builtin(path) {
        let mut out = FlowVal {
            random: true,
            params: BTreeSet::new(),
        };
        for av in &arg_vals {
            out.union_assign(av);
        }
        return out;
    }

    // 4. Unresolved builtin/unknown call: propagate argument flow but do NOT infer
    //    randomness from method-name substrings (e.g. `Util.sample` is deterministic).
    let mut out = FlowVal::default();
    for av in &arg_vals {
        out.union_assign(av);
    }
    out
}

fn eval_expr(
    expr: &Expr,
    env: &BTreeMap<String, FlowVal>,
    param_flows: &mut [ParamFlow],
    scope: &[String],
    summaries: &BTreeMap<String, FunctionFlowSummary>,
    names: &[String],
) -> FlowVal {
    match expr {
        Expr::InlineSample(inner) => {
            let _ = eval_expr(&inner.node, env, param_flows, scope, summaries, names);
            FlowVal {
                random: true,
                params: BTreeSet::new(),
            }
        }
        Expr::Ident(name) => env.get(name).cloned().unwrap_or_default(),
        Expr::Unary { expr: inner, .. }
        | Expr::Card(inner)
        | Expr::Prob(inner) => {
            eval_expr(&inner.node, env, param_flows, scope, summaries, names)
        }
        Expr::Binary { op, lhs, rhs } => {
            let lv = eval_expr(&lhs.node, env, param_flows, scope, summaries, names);
            let rv = eval_expr(&rhs.node, env, param_flows, scope, summaries, names);
            if matches!(op, BinOp::Xor | BinOp::Add | BinOp::Sub) {
                mark_params(&lv, param_flows, true, false);
                mark_params(&rv, param_flows, true, false);
            }
            lv.union(&rv)
        }
        Expr::Call {
            callee,
            using,
            args,
        } => {
            for (_, e) in using {
                let _ = eval_expr(&e.node, env, param_flows, scope, summaries, names);
            }
            if let Some(path) = expr_path(&callee.node) {
                eval_call(
                    &path,
                    args,
                    env,
                    param_flows,
                    scope,
                    summaries,
                    names,
                )
            } else {
                let _ = eval_expr(&callee.node, env, param_flows, scope, summaries, names);
                let mut out = FlowVal::default();
                for a in args {
                    let av = eval_expr(&a.value.node, env, param_flows, scope, summaries, names);
                    out.union_assign(&av);
                }
                out
            }
        }
        Expr::Field { base, .. } => {
            eval_expr(&base.node, env, param_flows, scope, summaries, names)
        }
        Expr::Index { base, index } => {
            let bv = eval_expr(&base.node, env, param_flows, scope, summaries, names);
            let iv = eval_expr(&index.node, env, param_flows, scope, summaries, names);
            bv.union(&iv)
        }
        Expr::Slice { base, start, end } => {
            let mut v = eval_expr(&base.node, env, param_flows, scope, summaries, names);
            if let Some(s) = start {
                v.union_assign(&eval_expr(&s.node, env, param_flows, scope, summaries, names));
            }
            if let Some(e) = end {
                v.union_assign(&eval_expr(&e.node, env, param_flows, scope, summaries, names));
            }
            v
        }
        Expr::Range { start, end, .. } => {
            let sv = eval_expr(&start.node, env, param_flows, scope, summaries, names);
            let ev = eval_expr(&end.node, env, param_flows, scope, summaries, names);
            sv.union(&ev)
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            let mut v = FlowVal::default();
            for x in xs {
                v.union_assign(&eval_expr(&x.node, env, param_flows, scope, summaries, names));
            }
            v
        }
        Expr::Map(entries) => {
            let mut v = FlowVal::default();
            for (k, val) in entries {
                v.union_assign(&eval_expr(&k.node, env, param_flows, scope, summaries, names));
                v.union_assign(&eval_expr(&val.node, env, param_flows, scope, summaries, names));
            }
            v
        }
        Expr::ListComp {
            elem, iter, filter, ..
        }
        | Expr::SetComp {
            elem, iter, filter, ..
        } => {
            let mut v = eval_expr(&iter.node, env, param_flows, scope, summaries, names);
            v.union_assign(&eval_expr(&elem.node, env, param_flows, scope, summaries, names));
            if let Some(f) = filter {
                v.union_assign(&eval_expr(&f.node, env, param_flows, scope, summaries, names));
            }
            v
        }
        Expr::Lambda { body, .. } => match body {
            LambdaBody::Expr(e) => {
                eval_expr(&e.node, env, param_flows, scope, summaries, names)
            }
            LambdaBody::Block(stmts) => {
                let mut env2 = env.clone();
                let mut out = FlowVal::default();
                eval_stmts(
                    stmts,
                    &mut env2,
                    param_flows,
                    &mut out,
                    scope,
                    summaries,
                    names,
                );
                out
            }
        },
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            let _ = eval_expr(&cond.node, env, param_flows, scope, summaries, names);
            let tv = eval_expr(&then_expr.node, env, param_flows, scope, summaries, names);
            let ev = eval_expr(&else_expr.node, env, param_flows, scope, summaries, names);
            tv.union(&ev)
        }
        Expr::Realizes { proto, func } => {
            let pv = eval_expr(&proto.node, env, param_flows, scope, summaries, names);
            let fv = eval_expr(&func.node, env, param_flows, scope, summaries, names);
            pv.union(&fv)
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            let mut v = eval_expr(&construction.node, env, param_flows, scope, summaries, names);
            v.union_assign(&eval_expr(&ideal.node, env, param_flows, scope, summaries, names));
            if let Some(s) = simulator {
                v.union_assign(&eval_expr(&s.node, env, param_flows, scope, summaries, names));
            }
            v
        }
        _ => FlowVal::default(),
    }
}
