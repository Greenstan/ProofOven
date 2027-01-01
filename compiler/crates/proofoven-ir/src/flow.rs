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

use crate::primitives::{lookup_primitive_or_alias, CapTag, ViewTrait};
use crate::stdlib_api;
use proofoven_syntax::{
    Attr, BinOp, CallArg, Expr, LambdaBody, Pattern, SourceFile, Span, Spanned, Stmt, TopDecl,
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
    /// Explicit `@roles(pad=...)` / `@roles(key=...)` / `@roles(nonce=...)` override.
    pub policy_override: Option<ParamPolicy>,
    /// Human-readable sink chain, e.g. `xor_bytes at line 8` or `MyPad.encrypt -> xor_bytes`.
    pub mask_sink: Option<String>,
    pub nonce_sink: Option<String>,
}

impl ParamFlow {
    /// Conservative policy projection used by freshness checks (Spec 18, Phase 3).
    pub fn policy(&self) -> ParamPolicy {
        if let Some(over) = self.policy_override {
            return over;
        }
        if self.used_in_mask {
            ParamPolicy::OneTimeMask
        } else if self.used_as_nonce {
            ParamPolicy::UniqueNonce
        } else {
            ParamPolicy::Reusable
        }
    }
}

/// Role of a callable for the decrypt exemption.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum CallableRole {
    #[default]
    Function,
    Encrypt,
    Decrypt,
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
    /// Encrypt/decrypt/plain role for interprocedural freshness.
    pub role: CallableRole,
    /// Parameter index carrying the plaintext/ciphertext data input, when identifiable.
    pub data_param: Option<usize>,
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
    suffix_index: BTreeMap<String, Option<String>>,
}

fn build_suffix_index<'a>(keys: impl IntoIterator<Item = &'a str>) -> BTreeMap<String, Option<String>> {
    let mut index: BTreeMap<String, Option<String>> = BTreeMap::new();
    for key in keys {
        for (idx, b) in key.bytes().enumerate() {
            if b == b'.' && idx + 1 < key.len() {
                let suffix = &key[idx + 1..];
                match index.get_mut(suffix) {
                    Some(slot) => {
                        if slot.as_deref() != Some(key) {
                            *slot = None;
                        }
                    }
                    None => {
                        index.insert(suffix.to_string(), Some(key.to_string()));
                    }
                }
            }
        }
    }
    index
}

impl ProgramFlowAnalysis {
    pub fn new(ast: &SourceFile) -> Self {
        let base = embedded_stdlib_summaries();
        let mut user_defs_by_name: BTreeMap<String, CallableDef<'_>> = BTreeMap::new();
        collect_decl_defs(&ast.items, &[], &mut user_defs_by_name);
        let user_defs: Vec<CallableDef<'_>> = user_defs_by_name.into_values().collect();
        let summaries = if user_defs.is_empty() {
            base.clone()
        } else if user_defs.iter().any(|d| base.contains_key(&d.qualified)) {
            let mut by_name: BTreeMap<String, CallableDef<'_>> = BTreeMap::new();
            for embedded in embedded_stdlib_asts() {
                collect_decl_defs(&embedded.items, &[], &mut by_name);
            }
            // Redefinitions that are identical to the embedded callable (same scope, params,
            // roles and body, spans included) change nothing, e.g. when a stdlib module is
            // itself being checked: reuse the cached fixed point instead of re-solving the
            // whole stdlib graph for every file.
            let only_identical = user_defs
                .iter()
                .filter(|d| base.contains_key(&d.qualified))
                .all(|d| by_name.get(&d.qualified).is_some_and(|e| same_callable(e, d)));
            if only_identical {
                let fresh: Vec<CallableDef<'_>> = user_defs
                    .into_iter()
                    .filter(|d| !base.contains_key(&d.qualified))
                    .collect();
                if fresh.is_empty() {
                    base.clone()
                } else {
                    solve_fixpoint(&fresh, base)
                }
            } else {
                // Genuine user shadowing of an embedded stdlib callable: recompute the
                // combined graph.
                for def in user_defs {
                    by_name.insert(def.qualified.clone(), def);
                }
                let all: Vec<CallableDef<'_>> = by_name.into_values().collect();
                solve_fixpoint(&all, &BTreeMap::new())
            }
        } else {
            solve_fixpoint(&user_defs, base)
        };
        let suffix_index = build_suffix_index(summaries.keys().map(String::as_str));
        Self {
            summaries,
            suffix_index,
        }
    }

    /// Resolve a callee expression to its flow summary (user fn / scheme method / self-hosted).
    pub fn resolve_callee(
        &self,
        callee: &Expr,
        scope: &[String],
    ) -> Option<(&str, &FunctionFlowSummary)> {
        let path = expr_path(callee)?;
        let name = resolve_callable(&path, scope, &self.summaries, &self.suffix_index)?;
        let summary = self.summaries.get(&name)?;
        // Safely map the key lifetime back to the map entry.
        let key = self
            .summaries
            .get_key_value(&name)
            .map(|(k, _)| k.as_str())?;
        Some((key, summary))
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
    role: CallableRole,
    role_overrides: BTreeMap<String, Vec<String>>,
}

fn strip_json_spans(val: &mut serde_json::Value) {
    match val {
        serde_json::Value::Object(map) => {
            map.remove("span");
            for v in map.values_mut() {
                strip_json_spans(v);
            }
        }
        serde_json::Value::Array(arr) => {
            for v in arr {
                strip_json_spans(v);
            }
        }
        _ => {}
    }
}

fn same_body_ignore_spans(a: &[Spanned<Stmt>], b: &[Spanned<Stmt>]) -> bool {
    if a == b {
        return true;
    }
    if a.len() != b.len() {
        return false;
    }
    let (Ok(mut va), Ok(mut vb)) = (serde_json::to_value(a), serde_json::to_value(b)) else {
        return false;
    };
    strip_json_spans(&mut va);
    strip_json_spans(&mut vb);
    va == vb
}

fn same_callable(a: &CallableDef<'_>, b: &CallableDef<'_>) -> bool {
    a.qualified == b.qualified
        && a.scope == b.scope
        && a.params == b.params
        && a.role == b.role
        && a.role_overrides == b.role_overrides
        && same_body_ignore_spans(a.body, b.body)
}

fn parse_roles_attr(attrs: &[Attr]) -> BTreeMap<String, Vec<String>> {
    let mut map = BTreeMap::new();
    for attr in attrs {
        if attr.name != "roles" {
            continue;
        }
        for arg in &attr.args {
            let Some(key) = &arg.name else { continue };
            match &arg.value.node {
                Expr::Str(s) if !s.is_empty() => {
                    map.insert(key.clone(), vec![s.clone()]);
                }
                Expr::List(elems) => {
                    let vals: Vec<String> = elems
                        .iter()
                        .filter_map(|e| match &e.node {
                            Expr::Str(s) if !s.is_empty() => Some(s.clone()),
                            _ => None,
                        })
                        .collect();
                    if !vals.is_empty() {
                        map.insert(key.clone(), vals);
                    }
                }
                _ => {}
            }
        }
    }
    map
}

fn has_inverse_attr(attrs: &[Attr]) -> bool {
    attrs.iter().any(|a| a.name == "inverse")
}

fn callable_role_for_fn(method_name: &str, attrs: &[Attr]) -> CallableRole {
    if has_inverse_attr(attrs) {
        return CallableRole::Decrypt;
    }
    match crate::schemes::canonical_method_role(method_name) {
        Some("encrypt") => CallableRole::Encrypt,
        Some("decrypt") => CallableRole::Decrypt,
        _ => CallableRole::Function,
    }
}

/// Cached summaries of the embedded self-hosted stdlib. Computed once per process;
/// user ASTs solve only their own callables on top of this fixed point unless they
/// shadow an embedded qualified name.
fn embedded_stdlib_summaries() -> &'static BTreeMap<String, FunctionFlowSummary> {
    static SUMMARIES: OnceLock<BTreeMap<String, FunctionFlowSummary>> = OnceLock::new();
    SUMMARIES.get_or_init(|| {
        let mut by_name: BTreeMap<String, CallableDef<'_>> = BTreeMap::new();
        for embedded in embedded_stdlib_asts() {
            collect_decl_defs(&embedded.items, &[], &mut by_name);
        }
        let defs: Vec<CallableDef<'_>> = by_name.into_values().collect();
        solve_fixpoint(&defs, &BTreeMap::new())
    })
}

fn collect_decl_defs<'a>(
    items: &'a [Spanned<TopDecl>],
    prefix: &[String],
    out: &mut BTreeMap<String, CallableDef<'a>>,
) {
    for item in items {
        match &item.node {
            TopDecl::Fn {
                attrs,
                name,
                params,
                body,
                ..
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
                        role: callable_role_for_fn(name, attrs),
                        role_overrides: parse_roles_attr(attrs),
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
            TopDecl::Impl { path, body, .. } => {
                let mut child = prefix.to_vec();
                child.extend(path.iter().cloned());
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
    /// Parameters syntactically/arithmetically reaching this value as a mask operand
    /// (cleared across opaque cryptographic primitive calls).
    mask_params: BTreeSet<usize>,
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
            mask_params: self
                .mask_params
                .union(&other.mask_params)
                .copied()
                .collect::<BTreeSet<_>>(),
        }
    }
    fn union_assign(&mut self, other: &FlowVal) {
        self.random |= other.random;
        self.params.extend(other.params.iter().copied());
        self.mask_params.extend(other.mask_params.iter().copied());
    }
    fn from_param(idx: usize) -> Self {
        let mut params = BTreeSet::new();
        params.insert(idx);
        let mut mask_params = BTreeSet::new();
        mask_params.insert(idx);
        FlowVal {
            random: false,
            params,
            mask_params,
        }
    }
}

fn solve_fixpoint(
    defs: &[CallableDef<'_>],
    base: &BTreeMap<String, FunctionFlowSummary>,
) -> BTreeMap<String, FunctionFlowSummary> {
    let mut summaries: BTreeMap<String, FunctionFlowSummary> = base.clone();
    for d in defs {
        summaries.insert(
            d.qualified.clone(),
            FunctionFlowSummary {
                qualified: d.qualified.clone(),
                params: d.params.clone(),
                param_flows: vec![ParamFlow::default(); d.params.len()],
                output_is_random: false,
                role: d.role,
                data_param: None,
            },
        );
    }

    // Monotone boolean dataflow over the call graph (recursion / mutual recursion converge).
    let suffix_index = build_suffix_index(summaries.keys().map(String::as_str));
    for _ in 0..64 {
        let mut next = summaries.clone();
        let mut changed = false;
        for def in defs {
            let mut computed = analyze_callable(def, &summaries, &suffix_index);
            // Keep the summary monotone across iterations.
            if let Some(prev) = next.get(&def.qualified) {
                computed.output_is_random |= prev.output_is_random;
                for (i, pf) in computed.param_flows.iter_mut().enumerate() {
                    if let Some(old) = prev.param_flows.get(i) {
                        pf.flows_to_output |= old.flows_to_output;
                        pf.used_in_mask |= old.used_in_mask;
                        pf.used_as_nonce |= old.used_as_nonce;
                        if pf.policy_override.is_none() {
                            pf.policy_override = old.policy_override;
                        }
                        if pf.mask_sink.is_none() {
                            pf.mask_sink = old.mask_sink.clone();
                        }
                        if pf.nonce_sink.is_none() {
                            pf.nonce_sink = old.nonce_sink.clone();
                        }
                    }
                }
                if computed.data_param.is_none() {
                    computed.data_param = prev.data_param;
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
    suffix_index: &BTreeMap<String, Option<String>>,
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
        suffix_index,
    );
    for (i, pf) in param_flows.iter_mut().enumerate() {
        pf.flows_to_output |= output.params.contains(&i);
    }
    // Stdlib primitive/scheme methods carry canonical API role metadata even when the
    // self-hosted body does not route the IV through a primitive nonce slot.
    let mut data_param = None;
    if let Some((owner, method)) = def.qualified.rsplit_once('.') {
        let owner_short = owner.rsplit('.').next().unwrap_or(owner);
        if let Some(spec) = crate::stdlib_api::lookup_arg_order(&format!("{owner_short}.{method}")) {
            for (idx, pname) in spec.params.iter().enumerate() {
                if let Some(pf) = param_flows.get_mut(idx) {
                    if matches!(*pname, "nonce" | "iv" | "rand" | "randomness") {
                        pf.used_as_nonce = true;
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
    suffix_index: &BTreeMap<String, Option<String>>,
) {
    for s in stmts {
        eval_stmt(
            &s.node,
            s.span,
            env,
            param_flows,
            output,
            scope,
            summaries,
            suffix_index,
        );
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
    suffix_index: &BTreeMap<String, Option<String>>,
) {
    match stmt {
        Stmt::Assign { pattern, value, .. } => {
            let val = eval_expr(&value.node, env, param_flows, scope, summaries, suffix_index);
            bind_pattern(pattern, &val, env);
        }
        Stmt::Sample { pattern, dist } => {
            let mut val = eval_expr(&dist.node, env, param_flows, scope, summaries, suffix_index);
            val.random = true;
            bind_pattern(pattern, &val, env);
        }
        Stmt::Recv { pattern, source, .. } => {
            let val = eval_expr(&source.node, env, param_flows, scope, summaries, suffix_index);
            bind_pattern(pattern, &val, env);
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            let _ = eval_expr(&cond.node, env, param_flows, scope, summaries, suffix_index);
        }
        Stmt::Print(xs) | Stmt::Log(xs) => {
            for x in xs {
                let _ = eval_expr(&x.node, env, param_flows, scope, summaries, suffix_index);
            }
        }
        Stmt::Output(e) | Stmt::Yield(e) => {
            let v = eval_expr(&e.node, env, param_flows, scope, summaries, suffix_index);
            output.union_assign(&v);
        }
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            let _ = eval_expr(&msg.node, env, param_flows, scope, summaries, suffix_index);
        }
        Stmt::Leak(args) | Stmt::Plot { args } => {
            for a in args {
                let _ = eval_expr(&a.value.node, env, param_flows, scope, summaries, suffix_index);
            }
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
            let v = eval_expr(&e.node, env, param_flows, scope, summaries, suffix_index);
            output.union_assign(&v);
        }
        Stmt::For {
            var, iter, body, ..
        } => {
            let it = eval_expr(&iter.node, env, param_flows, scope, summaries, suffix_index);
            bind_pattern(var, &it, env);
            for _ in 0..2 {
                eval_stmts(body, env, param_flows, output, scope, summaries, suffix_index);
            }
        }
        Stmt::While {
            cond,
            expected_iters,
            body,
        } => {
            let _ = eval_expr(&cond.node, env, param_flows, scope, summaries, suffix_index);
            if let Some(it) = expected_iters {
                let _ = eval_expr(&it.node, env, param_flows, scope, summaries, suffix_index);
            }
            for _ in 0..2 {
                eval_stmts(body, env, param_flows, output, scope, summaries, suffix_index);
            }
        }
        Stmt::Loop { body } => {
            for _ in 0..2 {
                eval_stmts(body, env, param_flows, output, scope, summaries, suffix_index);
            }
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let _ = eval_expr(&cond.node, env, param_flows, scope, summaries, suffix_index);
            let mut then_env = env.clone();
            eval_stmts(
                then_branch,
                &mut then_env,
                param_flows,
                output,
                scope,
                summaries,
                suffix_index,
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
                    suffix_index,
                );
            }
            *env = merge_envs(&then_env, &else_env);
        }
        Stmt::Match { scrutinee, arms } => {
            let _ = eval_expr(&scrutinee.node, env, param_flows, scope, summaries, suffix_index);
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
                    suffix_index,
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
            let _ = eval_expr(&e.node, env, param_flows, scope, summaries, suffix_index);
        }
        Stmt::Time { expr, iters, .. } => {
            let _ = eval_expr(&expr.node, env, param_flows, scope, summaries, suffix_index);
            if let Some(it) = iters {
                let _ = eval_expr(&it.node, env, param_flows, scope, summaries, suffix_index);
            }
        }
        Stmt::BigO { target, vary } => {
            let _ = eval_expr(&target.node, env, param_flows, scope, summaries, suffix_index);
            for (_, e) in vary {
                let _ = eval_expr(&e.node, env, param_flows, scope, summaries, suffix_index);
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
    suffix_index: &BTreeMap<String, Option<String>>,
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
        // Unique bare-name fallback via precomputed suffix index.
        return suffix_index.get(leaf.as_str()).and_then(|v| v.clone());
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
    suffix_index.get(joined.as_str()).and_then(|v| v.clone())
}

fn mark_params_with_sink(
    val: &FlowVal,
    param_flows: &mut [ParamFlow],
    mask: bool,
    nonce: bool,
    sink: Option<&str>,
) {
    if mask {
        for &pidx in &val.mask_params {
            if let Some(pf) = param_flows.get_mut(pidx) {
                pf.used_in_mask = true;
                if pf.mask_sink.is_none() {
                    pf.mask_sink = sink.map(str::to_string);
                }
            }
        }
    }
    if nonce {
        for &pidx in &val.params {
            if let Some(pf) = param_flows.get_mut(pidx) {
                pf.used_as_nonce = true;
                if pf.nonce_sink.is_none() {
                    pf.nonce_sink = sink.map(str::to_string);
                }
            }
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

fn flow_callee_path(callee: &Expr) -> Option<Vec<String>> {
    expr_path(callee)
}

/// Map call arguments to callable parameter indices, honoring named arguments and
/// Step-8b canonical stdlib parameter aliases (e.g. `data` -> `pt` for AES_CTR).
pub(crate) fn map_call_args_to_params(
    callee: &Expr,
    args: &[CallArg],
    params: &[String],
) -> Vec<(usize, usize)> {
    let spec = flow_callee_path(callee).and_then(|path| {
        if path.len() < 2 {
            return None;
        }
        let method = path.last()?;
        let owner = path[path.len() - 2].clone();
        let full = path.join(".");
        stdlib_api::lookup_arg_order(&full)
            .or_else(|| stdlib_api::lookup_arg_order(&format!("{owner}.{method}")))
    });
    let mut out = Vec::new();
    for (arg_idx, arg) in args.iter().enumerate() {
        let param_idx = if let Some(raw_name) = arg.name.as_deref() {
            if let Some(idx) = params.iter().position(|p| p == raw_name) {
                Some(idx)
            } else if let Some(sp) = spec {
                let canon = stdlib_api::canonical_named_param(sp, raw_name)
                    .unwrap_or(raw_name);
                sp.params
                    .iter()
                    .position(|p| *p == canon)
                    .filter(|pos| *pos < params.len())
                    .or_else(|| params.iter().position(|p| p == canon))
            } else {
                None
            }
        } else {
            (arg_idx < params.len()).then_some(arg_idx)
        };
        if let Some(pidx) = param_idx {
            out.push((arg_idx, pidx));
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn eval_call(
    callee_expr: &Expr,
    path: &[String],
    args: &[CallArg],
    env: &BTreeMap<String, FlowVal>,
    param_flows: &mut [ParamFlow],
    scope: &[String],
    summaries: &BTreeMap<String, FunctionFlowSummary>,
    suffix_index: &BTreeMap<String, Option<String>>,
) -> FlowVal {
    let arg_vals: Vec<FlowVal> = args
        .iter()
        .map(|a| eval_expr(&a.value.node, env, param_flows, scope, summaries, suffix_index))
        .collect();

    // Mark direct mask usage by runtime xor helpers.
    if is_mask_builtin(path) {
        let leaf = path.last().map(String::as_str).unwrap_or("mask");
        for v in &arg_vals {
            mark_params_with_sink(v, param_flows, true, false, Some(leaf));
        }
    }

    // 1. User or self-hosted callable summary.
    if let Some(callee_name) = resolve_callable(path, scope, summaries, suffix_index) {
        if let Some(sum) = summaries.get(&callee_name) {
            let mut out = FlowVal {
                random: sum.output_is_random,
                params: BTreeSet::new(),
                mask_params: BTreeSet::new(),
            };
            let mapping = map_call_args_to_params(callee_expr, args, &sum.params);
            for (arg_idx, param_idx) in mapping {
                let av = &arg_vals[arg_idx];
                let pf = sum.param_flows.get(param_idx).cloned().unwrap_or_default();
                match pf.policy() {
                    ParamPolicy::OneTimeMask => {
                        let sink = format!(
                            "{} -> {}",
                            callee_name,
                            pf.mask_sink.as_deref().unwrap_or("mask")
                        );
                        mark_params_with_sink(av, param_flows, true, false, Some(&sink));
                    }
                    ParamPolicy::UniqueNonce => {
                        let sink = format!(
                            "{} -> {}",
                            callee_name,
                            pf.nonce_sink.as_deref().unwrap_or("nonce")
                        );
                        mark_params_with_sink(av, param_flows, false, true, Some(&sink));
                    }
                    ParamPolicy::Reusable => {}
                }
                if pf.flows_to_output {
                    out.params.extend(av.params.iter().copied());
                }
                if av.random && pf.flows_to_output {
                    out.random = true;
                }
            }
            // Call results are opaque for mask-position provenance; callee policy
            // propagation above already marked the relevant caller parameters.
            return out;
        }
    }

    // 2. Resolved stdlib primitive call (dotted method or bare primitive function).
    if !path.is_empty() {
        let (owner, method, bare) = if path.len() >= 2 {
            (
                Some(path[..path.len() - 1].join(".")),
                path.last().map(String::as_str).unwrap_or(""),
                false,
            )
        } else {
            (Some(path[0].clone()), "", true)
        };
        if let Some(owner_s) = owner {
            if let Some(info) = lookup_primitive_or_alias(&owner_s) {
                let randomized = info.views.contains(&ViewTrait::RandomizedApi);
                let spec = if bare {
                    None
                } else {
                    stdlib_api::lookup_arg_order(&format!("{}.{}", info.name, method))
                        .or_else(|| stdlib_api::lookup_arg_order(&format!("{}.{}", owner_s, method)))
                };
                let spec_params = spec.map(|s| s.params);
                let has_stream_otp = info.caps.contains(&CapTag::StreamOtp);
                let mut saw_key_arg = false;
                for (j, av) in arg_vals.iter().enumerate() {
                    let arg_name = args
                        .get(j)
                        .and_then(|a| a.name.as_deref())
                        .or_else(|| spec_params.and_then(|p| p.get(j).copied()));
                    if arg_name.is_some_and(is_nonce_slot_name) {
                        mark_params_with_sink(
                            av,
                            param_flows,
                            false,
                            true,
                            Some(&format!("{}.{}", info.name, method)),
                        );
                    }
                    if has_stream_otp
                        && arg_name.is_some_and(|n| matches!(n, "key" | "k" | "pad"))
                    {
                        saw_key_arg = true;
                        mark_params_with_sink(
                            av,
                            param_flows,
                            true,
                            false,
                            Some(&format!("{} (StreamOtp)", info.name)),
                        );
                    }
                }
                if has_stream_otp && !saw_key_arg {
                    if let Some(av) = arg_vals.first() {
                        mark_params_with_sink(
                            av,
                            param_flows,
                            true,
                            false,
                            Some(&format!("{} (StreamOtp)", info.name)),
                        );
                    }
                }
                let mut out = FlowVal {
                    random: randomized,
                    params: BTreeSet::new(),
                    mask_params: BTreeSet::new(),
                };
                for av in &arg_vals {
                    out.params.extend(av.params.iter().copied());
                }
                return out;
            }
        }
    }

    // 3. Runtime sampling builtin (bare or distribution namespace only).
    if is_random_builtin(path) {
        let mut out = FlowVal {
            random: true,
            params: BTreeSet::new(),
            mask_params: BTreeSet::new(),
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

fn expr_is_multiplicative(expr: &Expr) -> bool {
    match expr {
        Expr::Binary { op, .. } => matches!(
            op,
            BinOp::Mul | BinOp::Div | BinOp::ClMul | BinOp::Pow
        ),
        _ => false,
    }
}

fn eval_expr(
    expr: &Expr,
    env: &BTreeMap<String, FlowVal>,
    param_flows: &mut [ParamFlow],
    scope: &[String],
    summaries: &BTreeMap<String, FunctionFlowSummary>,
    suffix_index: &BTreeMap<String, Option<String>>,
) -> FlowVal {
    match expr {
        Expr::InlineSample(inner) => {
            let _ = eval_expr(&inner.node, env, param_flows, scope, summaries, suffix_index);
            FlowVal {
                random: true,
                params: BTreeSet::new(),
                mask_params: BTreeSet::new(),
            }
        }
        Expr::Ident(name) => env.get(name).cloned().unwrap_or_default(),
        Expr::Unary { expr: inner, .. }
        | Expr::Card(inner)
        | Expr::Prob(inner) => {
            eval_expr(&inner.node, env, param_flows, scope, summaries, suffix_index)
        }
        Expr::Binary { op, lhs, rhs } => {
            let lv = eval_expr(&lhs.node, env, param_flows, scope, summaries, suffix_index);
            let rv = eval_expr(&rhs.node, env, param_flows, scope, summaries, suffix_index);
            let is_add_mask = matches!(op, BinOp::Add | BinOp::Sub)
                && !expr_is_multiplicative(&lhs.node)
                && !expr_is_multiplicative(&rhs.node);
            if matches!(op, BinOp::Xor) {
                mark_params_with_sink(&lv, param_flows, true, false, Some("xor"));
                mark_params_with_sink(&rv, param_flows, true, false, Some("xor"));
            } else if is_add_mask {
                mark_params_with_sink(&lv, param_flows, true, false, Some("additive mask"));
                mark_params_with_sink(&rv, param_flows, true, false, Some("additive mask"));
            }
            lv.union(&rv)
        }
        Expr::Call {
            callee,
            using,
            args,
        } => {
            for (_, e) in using {
                let _ = eval_expr(&e.node, env, param_flows, scope, summaries, suffix_index);
            }
            if let Some(path) = expr_path(&callee.node) {
                eval_call(
                    &callee.node,
                    &path,
                    args,
                    env,
                    param_flows,
                    scope,
                    summaries,
                    suffix_index,
                )
            } else {
                let _ = eval_expr(&callee.node, env, param_flows, scope, summaries, suffix_index);
                let mut out = FlowVal::default();
                for a in args {
                    let av = eval_expr(&a.value.node, env, param_flows, scope, summaries, suffix_index);
                    out.union_assign(&av);
                }
                out
            }
        }
        Expr::Field { base, .. } => {
            eval_expr(&base.node, env, param_flows, scope, summaries, suffix_index)
        }
        Expr::Index { base, index } => {
            let bv = eval_expr(&base.node, env, param_flows, scope, summaries, suffix_index);
            let iv = eval_expr(&index.node, env, param_flows, scope, summaries, suffix_index);
            bv.union(&iv)
        }
        Expr::Slice { base, start, end } => {
            let mut v = eval_expr(&base.node, env, param_flows, scope, summaries, suffix_index);
            if let Some(s) = start {
                v.union_assign(&eval_expr(&s.node, env, param_flows, scope, summaries, suffix_index));
            }
            if let Some(e) = end {
                v.union_assign(&eval_expr(&e.node, env, param_flows, scope, summaries, suffix_index));
            }
            v
        }
        Expr::Range { start, end, .. } => {
            let sv = eval_expr(&start.node, env, param_flows, scope, summaries, suffix_index);
            let ev = eval_expr(&end.node, env, param_flows, scope, summaries, suffix_index);
            sv.union(&ev)
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            let mut v = FlowVal::default();
            for x in xs {
                v.union_assign(&eval_expr(&x.node, env, param_flows, scope, summaries, suffix_index));
            }
            v
        }
        Expr::Map(entries) => {
            let mut v = FlowVal::default();
            for (k, val) in entries {
                v.union_assign(&eval_expr(&k.node, env, param_flows, scope, summaries, suffix_index));
                v.union_assign(&eval_expr(&val.node, env, param_flows, scope, summaries, suffix_index));
            }
            v
        }
        Expr::ListComp {
            elem, iter, filter, ..
        }
        | Expr::SetComp {
            elem, iter, filter, ..
        } => {
            let mut v = eval_expr(&iter.node, env, param_flows, scope, summaries, suffix_index);
            v.union_assign(&eval_expr(&elem.node, env, param_flows, scope, summaries, suffix_index));
            if let Some(f) = filter {
                v.union_assign(&eval_expr(&f.node, env, param_flows, scope, summaries, suffix_index));
            }
            v
        }
        Expr::Lambda { body, .. } => match body {
            LambdaBody::Expr(e) => {
                eval_expr(&e.node, env, param_flows, scope, summaries, suffix_index)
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
                    suffix_index,
                );
                out
            }
        },
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            let _ = eval_expr(&cond.node, env, param_flows, scope, summaries, suffix_index);
            let tv = eval_expr(&then_expr.node, env, param_flows, scope, summaries, suffix_index);
            let ev = eval_expr(&else_expr.node, env, param_flows, scope, summaries, suffix_index);
            tv.union(&ev)
        }
        Expr::Realizes { proto, func } => {
            let pv = eval_expr(&proto.node, env, param_flows, scope, summaries, suffix_index);
            let fv = eval_expr(&func.node, env, param_flows, scope, summaries, suffix_index);
            pv.union(&fv)
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            let mut v = eval_expr(&construction.node, env, param_flows, scope, summaries, suffix_index);
            v.union_assign(&eval_expr(&ideal.node, env, param_flows, scope, summaries, suffix_index));
            if let Some(s) = simulator {
                v.union_assign(&eval_expr(&s.node, env, param_flows, scope, summaries, suffix_index));
            }
            v
        }
        _ => FlowVal::default(),
    }
}
