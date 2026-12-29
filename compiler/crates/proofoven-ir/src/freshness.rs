//! Sink-based interprocedural freshness checking for `<-$` samples (Spec 18).
//!
//! Phase 1 extracts the former typechecker §14 pass into its own module and models
//! each sample by a stable `SampleId` plus a variable -> binding map. Phase 2 adds
//! aliases, slices, comprehensions/lambdas, and tuple/if bindings. Phase 3 consumes
//! the shared per-parameter `ProgramFlowAnalysis` summaries from `flow.rs`.

use crate::flow::{ParamPolicy, ProgramFlowAnalysis};
use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::{collect_expr_idents, collect_pattern_idents, format_expr};
use crate::primitives::{lookup_primitive_or_alias, CapTag};
use crate::types::TypedIr;
use proofoven_syntax::{
    BinOp, CallArg, Expr, GamePatch, LambdaBody, Pattern, ProtoStmt, Span, Spanned, Stmt, TopDecl,
    UnaryOp,
};
use std::collections::{BTreeMap, BTreeSet};

type SampleId = usize;

/// Freshness policy violated by a reuse finding (Spec 18 Phase 3/6).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReusePolicy {
    OneTimeMask,
    UniqueNonce,
}

/// Operation that consumed the one-time mask (for attack re-execution checks).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReuseOperation {
    Xor,
    Additive,
    Unknown,
}

/// Structured finding exposed to the attack engine (`BRK-25`, Spec 18 Phase 6).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KeyReuseFinding {
    pub target: String,
    pub in_function: bool,
    pub var_name: String,
    pub policy: ReusePolicy,
    pub operation: ReuseOperation,
    pub modulus: Option<u64>,
    pub span: Span,
}

/// Half-open slice range `[start, end)` relative to the sampled value.
/// `start == None` means unknown bounds (conservatively the whole sample).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct SliceRange {
    start: Option<u64>,
    end: Option<u64>,
}

impl SliceRange {
    fn full() -> Self {
        Self {
            start: Some(0),
            end: None,
        }
    }

    fn unknown() -> Self {
        Self {
            start: None,
            end: None,
        }
    }

    fn overlaps(&self, other: &SliceRange) -> bool {
        let (Some(as_), Some(bs)) = (self.start, other.start) else {
            return true;
        };
        let ae = self.end.unwrap_or(u64::MAX);
        let be = other.end.unwrap_or(u64::MAX);
        as_ < be && bs < ae
    }

    fn union(&self, other: &SliceRange) -> SliceRange {
        if self.start.is_none() || other.start.is_none() {
            return SliceRange::unknown();
        }
        let start = Some(self.start.unwrap().min(other.start.unwrap()));
        let end = match (self.end, other.end) {
            (Some(a), Some(b)) => Some(a.max(b)),
            _ => None,
        };
        SliceRange { start, end }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Binding {
    sample: SampleId,
    range: SliceRange,
}

#[derive(Debug, Clone)]
struct NonceSampleInfo {
    var_name: String,
    loop_depth: usize,
    /// Constant modulus for additive masks when the sample distribution names one.
    modulus: Option<u64>,
    /// Nonce/randomness sink calls: (span, description, range).
    sink_uses: Vec<(Span, String, SliceRange)>,
    /// Distinct plaintext expressions masked by this pad: (span, repr, range).
    otp_plaintexts: Vec<(Span, String, SliceRange)>,
    /// Variables known to hold ciphertexts produced with this pad.
    otp_ciphertexts: BTreeSet<String>,
}

#[derive(Debug, Clone, Default)]
struct NonceEnv {
    samples: BTreeMap<SampleId, NonceSampleInfo>,
    bindings: BTreeMap<String, Binding>,
    /// Ciphertext variables -> sample ids whose pad encrypted them.
    ct_bindings: BTreeMap<String, BTreeSet<SampleId>>,
    /// Local constant environment for slice-bound folding.
    consts: BTreeMap<String, i64>,
    /// Most recent protocol wire value (`A -> B: msg`) for renamed `Recv` aliases.
    last_sent: Option<Expr>,
}

impl NonceEnv {
    /// Merge only recorded uses from another environment (comprehension/lambda bodies).
    fn absorb_uses_from(&mut self, other: &NonceEnv) {
        for (id, info) in &other.samples {
            if !self.samples.contains_key(id) {
                self.samples.insert(*id, info.clone());
                continue;
            }
            let entry = self.samples.get_mut(id).unwrap();
            for (sp, desc, range) in &info.sink_uses {
                if !entry
                    .sink_uses
                    .iter()
                    .any(|(s, d, r)| s.start == sp.start && s.end == sp.end && d == desc && r == range)
                {
                    entry.sink_uses.push((*sp, desc.clone(), *range));
                }
            }
            for (sp, pt, range) in &info.otp_plaintexts {
                if !entry
                    .otp_plaintexts
                    .iter()
                    .any(|(s, p, r)| s.start == sp.start && s.end == sp.end && p == pt && r == range)
                {
                    entry.otp_plaintexts.push((*sp, pt.clone(), *range));
                }
            }
            entry
                .otp_ciphertexts
                .extend(info.otp_ciphertexts.iter().cloned());
        }
        for (k, v) in &other.ct_bindings {
            self.ct_bindings
                .entry(k.clone())
                .or_default()
                .extend(v.iter().copied());
        }
    }

    fn merge_branches(&mut self, a: &NonceEnv, b: &NonceEnv) {
        // Merge sample use records from both branches without duplicating pre-existing
        // records already present in `self`.
        self.absorb_uses_from(a);
        self.absorb_uses_from(b);

        // Variable aliases survive only if both branches agree on the identical binding.
        let mut next_bindings = BTreeMap::new();
        for (k, ab) in &a.bindings {
            if b.bindings.get(k) == Some(ab) {
                next_bindings.insert(k.clone(), *ab);
            }
        }
        self.bindings = next_bindings;

        let mut next_ct = BTreeMap::new();
        for (k, av) in &a.ct_bindings {
            if let Some(bv) = b.ct_bindings.get(k) {
                let mut merged = av.clone();
                merged.extend(bv.iter().copied());
                next_ct.insert(k.clone(), merged);
            }
        }
        self.ct_bindings = next_ct;

        let mut next_consts = BTreeMap::new();
        for (k, av) in &a.consts {
            if b.consts.get(k) == Some(av) {
                next_consts.insert(k.clone(), *av);
            }
        }
        self.consts = next_consts;
    }
}

struct FreshnessChecker<'a> {
    flow: &'a ProgramFlowAnalysis,
    diags: &'a mut Vec<DiagnosticEnvelope>,
    findings: Vec<KeyReuseFinding>,
    current_target: Option<String>,
    current_is_function: bool,
    next_sample_id: SampleId,
    /// When true (`@allow(two_time_pad)`), downgrade errors to warnings.
    allow_two_time_pad: bool,
}

pub(crate) fn check_nonce_freshness_decls(
    ir: &TypedIr,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let flow = ProgramFlowAnalysis::new(&ir.ast);
    let mut root_consts = BTreeMap::new();
    collect_root_constants(&ir.ast.items, &mut root_consts);
    let mut checker = FreshnessChecker {
        flow: &flow,
        diags,
        findings: Vec::new(),
        current_target: None,
        current_is_function: false,
        next_sample_id: 0,
        allow_two_time_pad: file_allows_two_time_pad(&ir.ast.source),
    };
    checker.check_items(&ir.ast.items, &[], &root_consts);
}

/// Scan declarations for `OneTimeMask` / `UniqueNonce` reuse findings without
/// emitting diagnostics (used by the Phase 6 `BRK-25` attack re-execution probe).
pub fn scan_key_reuse(ir: &TypedIr) -> Vec<KeyReuseFinding> {
    let flow = ProgramFlowAnalysis::new(&ir.ast);
    let mut root_consts = BTreeMap::new();
    collect_root_constants(&ir.ast.items, &mut root_consts);
    let mut diags = Vec::new();
    let mut checker = FreshnessChecker {
        flow: &flow,
        diags: &mut diags,
        findings: Vec::new(),
        current_target: None,
        current_is_function: false,
        next_sample_id: 0,
        allow_two_time_pad: file_allows_two_time_pad(&ir.ast.source),
    };
    checker.check_items(&ir.ast.items, &[], &root_consts);
    checker.findings
}

fn collect_root_constants(items: &[Spanned<TopDecl>], out: &mut BTreeMap<String, i64>) {
    for item in items {
        match &item.node {
            TopDecl::SecParam {
                name,
                default: Some(def),
            } => {
                if let Some(v) = eval_const_int(&def.node, out) {
                    out.insert(name.clone(), v);
                }
            }
            TopDecl::Module { params, body, .. } | TopDecl::Scheme { params, body, .. } => {
                let mut local = out.clone();
                for p in params {
                    if let Some(def) = &p.default {
                        if let Some(v) = eval_const_int(&def.node, &local) {
                            local.insert(p.name.clone(), v);
                        }
                    }
                }
                collect_root_constants(body, &mut local);
            }
            TopDecl::Algebra { params, body, .. } => {
                let mut local = out.clone();
                for p in params {
                    if let Some(def) = &p.default {
                        if let Some(v) = eval_const_int(&def.node, &local) {
                            local.insert(p.name.clone(), v);
                        }
                    }
                }
                collect_root_constants(body, &mut local);
            }
            _ => {}
        }
    }
}

fn parse_dist_modulus(expr: &Expr, consts: &BTreeMap<String, i64>) -> Option<u64> {
    match expr {
        Expr::Ident(s) => {
            if let Some(rest) = s.strip_prefix("Z_") {
                return rest.parse::<u64>().ok().filter(|q| *q > 0);
            }
            if let Some(rest) = s.strip_prefix("F_") {
                return rest.parse::<u64>().ok().filter(|q| *q > 0);
            }
            None
        }
        Expr::Call { callee, args, .. } => {
            let name = match &callee.node {
                Expr::Ident(s) => Some(s.as_str()),
                Expr::Field { field, .. } => Some(field.as_str()),
                _ => None,
            };
            match name {
                Some("Z" | "ZMod" | "Field" | "F") => args
                    .first()
                    .and_then(|a| eval_const_int(&a.value.node, consts))
                    .and_then(|v| (v > 0).then_some(v as u64)),
                Some("uniform") => args
                    .first()
                    .and_then(|a| parse_dist_modulus(&a.value.node, consts)),
                _ => None,
            }
        }
        _ => None,
    }
}

fn eval_const_int(expr: &Expr, consts: &BTreeMap<String, i64>) -> Option<i64> {
    match expr {
        Expr::Int(n) => i64::try_from(*n).ok(),
        Expr::BigInt(s) => s.parse::<i64>().ok(),
        Expr::Ident(s) => consts.get(s).copied(),
        Expr::Unary { op, expr } => match op {
            UnaryOp::Neg => eval_const_int(&expr.node, consts)?.checked_neg(),
            _ => None,
        },
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_const_int(&lhs.node, consts)?;
            let r = eval_const_int(&rhs.node, consts)?;
            match op {
                BinOp::Add => l.checked_add(r),
                BinOp::Sub => l.checked_sub(r),
                BinOp::Mul => l.checked_mul(r),
                BinOp::Div if r != 0 => l.checked_div(r),
                BinOp::Mod if r != 0 => l.checked_rem(r),
                _ => None,
            }
        }
        _ => None,
    }
}

impl<'a> FreshnessChecker<'a> {
    fn check_items(
        &mut self,
        items: &[Spanned<TopDecl>],
        prefix: &[String],
        consts: &BTreeMap<String, i64>,
    ) {
        for item in items {
            let mut local_consts = consts.clone();
            match &item.node {
                TopDecl::Module {
                    attrs, name, params, body, ..
                }
                | TopDecl::Scheme {
                    attrs, name, params, body, ..
                } => {
                    for p in params {
                        if let Some(def) = &p.default {
                            if let Some(v) = eval_const_int(&def.node, &local_consts) {
                                local_consts.insert(p.name.clone(), v);
                            }
                        }
                    }
                    let mut child = prefix.to_vec();
                    child.push(name.clone());
                    let prev_allow = self.allow_two_time_pad;
                    self.allow_two_time_pad |= has_allow_two_time_pad(attrs);
                    self.check_items(body, &child, &local_consts);
                    self.allow_two_time_pad = prev_allow;
                }
                TopDecl::Algebra {
                    attrs, name, params, body, ..
                } => {
                    for p in params {
                        if let Some(def) = &p.default {
                            if let Some(v) = eval_const_int(&def.node, &local_consts) {
                                local_consts.insert(p.name.clone(), v);
                            }
                        }
                    }
                    let mut child = prefix.to_vec();
                    child.push(name.clone());
                    let prev_allow = self.allow_two_time_pad;
                    self.allow_two_time_pad |= has_allow_two_time_pad(attrs);
                    self.check_items(body, &child, &local_consts);
                    self.allow_two_time_pad = prev_allow;
                }
                TopDecl::Impl { attrs, path, body, .. } => {
                    let mut child = prefix.to_vec();
                    child.extend(path.iter().cloned());
                    let prev_allow = self.allow_two_time_pad;
                    self.allow_two_time_pad |= has_allow_two_time_pad(attrs);
                    self.check_items(body, &child, &local_consts);
                    self.allow_two_time_pad = prev_allow;
                }
                TopDecl::Fn {
                    attrs,
                    name,
                    params,
                    body,
                    ..
                } => {
                    for p in params {
                        if let Some(def) = &p.default {
                            if let Some(v) = eval_const_int(&def.node, &local_consts) {
                                local_consts.insert(p.name.clone(), v);
                            }
                        }
                    }
                    let allow = has_allow_two_time_pad(attrs);
                    let prev_allow = self.allow_two_time_pad;
                    self.allow_two_time_pad |= allow;
                    let mut target_parts = prefix.to_vec();
                    target_parts.push(name.clone());
                    let prev_target = self.current_target.replace(target_parts.join("."));
                    let prev_is_fn = self.current_is_function;
                    self.current_is_function = true;
                    let mut env = NonceEnv {
                        consts: local_consts.clone(),
                        ..NonceEnv::default()
                    };
                    self.check_stmts(body, 0, &mut env, prefix);
                    self.current_target = prev_target;
                    self.current_is_function = prev_is_fn;
                    self.allow_two_time_pad = prev_allow;
                }
                TopDecl::Reduction { attrs, body, .. }
                | TopDecl::Simulator { attrs, body, .. }
                | TopDecl::Oracle { attrs, body, .. } => {
                    let allow = has_allow_two_time_pad(attrs);
                    let prev_allow = self.allow_two_time_pad;
                    self.allow_two_time_pad |= allow;
                    let mut env = NonceEnv {
                        consts: local_consts.clone(),
                        ..NonceEnv::default()
                    };
                    self.check_stmts(body, 0, &mut env, prefix);
                    self.allow_two_time_pad = prev_allow;
                }
                TopDecl::Protocol { attrs, body, .. } | TopDecl::Functionality { attrs, body, .. } => {
                    let allow = has_allow_two_time_pad(attrs);
                    let prev_allow = self.allow_two_time_pad;
                    self.allow_two_time_pad |= allow;
                    let mut env = NonceEnv {
                        consts: local_consts.clone(),
                        ..NonceEnv::default()
                    };
                    self.check_proto(body, 0, &mut env, prefix);
                    self.allow_two_time_pad = prev_allow;
                }
                TopDecl::Game {
                    attrs,
                    name,
                    patches,
                    body,
                    ..
                } => {
                    let allow = has_allow_two_time_pad(attrs);
                    let prev_allow = self.allow_two_time_pad;
                    self.allow_two_time_pad |= allow;
                    let mut target_parts = prefix.to_vec();
                    target_parts.push(name.clone());
                    let prev_target = self.current_target.replace(target_parts.join("."));
                    let prev_is_fn = self.current_is_function;
                    self.current_is_function = false;
                    let mut env = NonceEnv {
                        consts: local_consts.clone(),
                        ..NonceEnv::default()
                    };
                    for p in patches {
                        match &p.node {
                            GamePatch::OnHandler { body: hb, .. } => {
                                let mut henv = env.clone();
                                self.check_stmts(hb, 0, &mut henv, prefix);
                            }
                            GamePatch::Stmt(s) => {
                                let slice = [Spanned::new(s.clone(), p.span)];
                                self.check_stmts(&slice, 0, &mut env, prefix);
                            }
                            _ => {}
                        }
                    }
                    self.check_stmts(body, 0, &mut env, prefix);
                    self.current_target = prev_target;
                    self.current_is_function = prev_is_fn;
                    self.allow_two_time_pad = prev_allow;
                }
                TopDecl::Assumption { attrs, body, games, .. } => {
                    let allow = has_allow_two_time_pad(attrs);
                    let prev_allow = self.allow_two_time_pad;
                    self.allow_two_time_pad |= allow;
                    let mut env = NonceEnv {
                        consts: local_consts.clone(),
                        ..NonceEnv::default()
                    };
                    self.check_stmts(body, 0, &mut env, prefix);
                    self.check_items(games, prefix, &local_consts);
                    self.allow_two_time_pad = prev_allow;
                }
                TopDecl::Stmt(s) => {
                    // Top-level script statements were not part of the original pass;
                    // keep that scope stable.
                    let _ = s;
                }
                _ => {}
            }
        }
    }

    fn check_proto(
        &mut self,
        stmts: &[Spanned<ProtoStmt>],
        loop_depth: usize,
        env: &mut NonceEnv,
        scope: &[String],
    ) {
        for item in stmts {
            match &item.node {
                ProtoStmt::State(fields) => {
                    for (name, e) in fields {
                        self.check_expr(&e.node, e.span, &[], loop_depth, env, scope);
                        self.bind_pattern_from_expr(
                            &Pattern::Ident(name.clone()),
                            &e.node,
                            env,
                            loop_depth,
                        );
                    }
                }
                ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                    self.check_proto(body, loop_depth, env, scope);
                }
                ProtoStmt::LoopRound { body, .. } => {
                    self.check_proto(body, loop_depth + 1, env, scope);
                }
                ProtoStmt::PartyBlock { body, .. } => {
                    self.check_stmts(body, loop_depth, env, scope);
                }
                ProtoStmt::OnHandler { body, .. } => {
                    let mut henv = env.clone();
                    self.check_stmts(body, loop_depth, &mut henv, scope);
                }
                ProtoStmt::SendArrow { msg, .. } => {
                    self.check_expr(&msg.node, msg.span, &[], loop_depth, env, scope);
                    env.last_sent = Some(msg.node.clone());
                }
                ProtoStmt::Stmt(s) => {
                    let slice = [Spanned::new(s.clone(), item.span)];
                    self.check_stmts(&slice, loop_depth, env, scope);
                }
            }
        }
    }

    fn check_stmts(
        &mut self,
        stmts: &[Spanned<Stmt>],
        loop_depth: usize,
        env: &mut NonceEnv,
        scope: &[String],
    ) {
        for s in stmts {
            self.check_stmt(&s.node, s.span, loop_depth, env, scope);
        }
    }

    fn check_stmt(
        &mut self,
        stmt: &Stmt,
        _span: Span,
        loop_depth: usize,
        env: &mut NonceEnv,
        scope: &[String],
    ) {
        match stmt {
            Stmt::Sample { pattern, dist } => {
                self.check_expr(&dist.node, dist.span, &[], loop_depth, env, scope);
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                if !bound.is_empty() {
                    let id = self.next_sample_id;
                    self.next_sample_id += 1;
                    env.samples.insert(
                        id,
                        NonceSampleInfo {
                            var_name: bound.first().cloned().unwrap_or_default(),
                            loop_depth,
                            modulus: parse_dist_modulus(&dist.node, &env.consts),
                            sink_uses: Vec::new(),
                            otp_plaintexts: Vec::new(),
                            otp_ciphertexts: BTreeSet::new(),
                        },
                    );
                    for v in bound {
                        env.bindings.insert(
                            v.clone(),
                            Binding {
                                sample: id,
                                range: SliceRange::full(),
                            },
                        );
                        env.ct_bindings.remove(&v);
                    }
                }
            }
            Stmt::Assign { pattern, value, .. } => {
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for v in &bound {
                    env.bindings.remove(v);
                    env.ct_bindings.remove(v);
                }
                self.check_expr(&value.node, value.span, &bound, loop_depth, env, scope);
                if matches!(value.node, Expr::InlineSample(_)) {
                    if !bound.is_empty() {
                        let id = self.next_sample_id;
                        self.next_sample_id += 1;
                        env.samples.insert(
                            id,
                            NonceSampleInfo {
                                var_name: bound.first().cloned().unwrap_or_default(),
                                loop_depth,
                                modulus: match &value.node {
                                    Expr::InlineSample(inner) => {
                                        parse_dist_modulus(&inner.node, &env.consts)
                                    }
                                    _ => None,
                                },
                                sink_uses: Vec::new(),
                                otp_plaintexts: Vec::new(),
                                otp_ciphertexts: BTreeSet::new(),
                            },
                        );
                        for v in bound {
                            env.bindings.insert(
                                v.clone(),
                                Binding {
                                    sample: id,
                                    range: SliceRange::full(),
                                },
                            );
                            env.ct_bindings.remove(&v);
                        }
                    }
                } else {
                    self.bind_pattern_from_expr(pattern, &value.node, env, loop_depth);
                }
                if let (Pattern::Ident(name), Some(c)) =
                    (pattern, eval_const_int(&value.node, &env.consts))
                {
                    env.consts.insert(name.clone(), c);
                }
            }
            Stmt::Recv { pattern, source, .. } => {
                let mut bound_pre = Vec::new();
                collect_pattern_idents(pattern, &mut bound_pre);
                for v in &bound_pre {
                    env.bindings.remove(v);
                    env.ct_bindings.remove(v);
                }
                self.check_expr(&source.node, source.span, &[], loop_depth, env, scope);
                let mut resolved = false;
                if self.binding_of_expr(&source.node, env).is_some() {
                    self.bind_pattern_from_expr(pattern, &source.node, env, loop_depth);
                    resolved = true;
                }
                if let Some(ct) = self.ct_bindings_of_expr(&source.node, env) {
                    let mut bound = Vec::new();
                    collect_pattern_idents(pattern, &mut bound);
                    for v in bound {
                        env.ct_bindings.insert(v, ct.clone());
                    }
                    resolved = true;
                }
                if !resolved {
                    if let Some(last) = env.last_sent.clone() {
                        self.bind_pattern_from_expr(pattern, &last, env, loop_depth);
                        if let Some(ct) = self.ct_bindings_of_expr(&last, env) {
                            let mut bound = Vec::new();
                            collect_pattern_idents(pattern, &mut bound);
                            for v in bound {
                                env.ct_bindings.insert(v, ct.clone());
                            }
                        }
                    } else {
                        let mut bound = Vec::new();
                        collect_pattern_idents(pattern, &mut bound);
                        for v in bound {
                            env.bindings.remove(&v);
                            env.ct_bindings.remove(&v);
                        }
                    }
                }
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                self.check_expr(&cond.node, cond.span, &[], loop_depth, env, scope);
            }
            Stmt::Print(xs) | Stmt::Log(xs) => {
                for x in xs {
                    self.check_expr(&x.node, x.span, &[], loop_depth, env, scope);
                }
            }
            Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
                self.check_expr(&e.node, e.span, &[], loop_depth, env, scope);
            }
            Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
                self.check_expr(&msg.node, msg.span, &[], loop_depth, env, scope);
            }
            Stmt::Leak(args) | Stmt::Plot { args } => {
                for a in args {
                    self.check_expr(&a.value.node, a.value.span, &[], loop_depth, env, scope);
                }
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                self.check_expr(&e.node, e.span, &[], loop_depth, env, scope);
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.check_expr(&cond.node, cond.span, &[], loop_depth, env, scope);
                let mut then_env = env.clone();
                self.check_stmts(then_branch, loop_depth, &mut then_env, scope);
                let mut else_env = env.clone();
                if let Some(eb) = else_branch {
                    self.check_stmts(eb, loop_depth, &mut else_env, scope);
                }
                env.merge_branches(&then_env, &else_env);
            }
            Stmt::Match { scrutinee, arms } => {
                self.check_expr(&scrutinee.node, scrutinee.span, &[], loop_depth, env, scope);
                let mut merged = env.clone();
                for (_, arm_body) in arms {
                    let mut arm_env = env.clone();
                    self.check_stmts(arm_body, loop_depth, &mut arm_env, scope);
                    merged.merge_branches(&arm_env, env);
                }
                *env = merged;
            }
            Stmt::For {
                var, iter, body, ..
            } => {
                self.check_expr(&iter.node, iter.span, &[], loop_depth, env, scope);
                let mut bound = Vec::new();
                collect_pattern_idents(var, &mut bound);
                for v in bound {
                    env.bindings.remove(&v);
                    env.ct_bindings.remove(&v);
                }
                self.check_stmts(body, loop_depth + 1, env, scope);
            }
            Stmt::While {
                cond, body, ..
            } => {
                self.check_expr(&cond.node, cond.span, &[], loop_depth, env, scope);
                self.check_stmts(body, loop_depth + 1, env, scope);
            }
            Stmt::Loop { body } => {
                self.check_stmts(body, loop_depth + 1, env, scope);
            }
            Stmt::Time { expr, iters, .. } => {
                self.check_expr(&expr.node, expr.span, &[], loop_depth, env, scope);
                if let Some(it) = iters {
                    self.check_expr(&it.node, it.span, &[], loop_depth, env, scope);
                }
            }
            Stmt::BigO { target, vary } => {
                self.check_expr(&target.node, target.span, &[], loop_depth, env, scope);
                for (_, e) in vary {
                    self.check_expr(&e.node, e.span, &[], loop_depth, env, scope);
                }
            }
            Stmt::StepRound { round } => {
                self.check_expr(&round.node, round.span, &[], loop_depth, env, scope);
            }
            _ => {}
        }
    }
}

impl<'a> FreshnessChecker<'a> {
    fn binding_of_expr(&self, expr: &Expr, env: &NonceEnv) -> Option<Binding> {
        match expr {
            Expr::Ident(name) => env.bindings.get(name).cloned(),
            Expr::Slice { base, start, end } => {
                let base_b = self.binding_of_expr(&base.node, env)?;
                let a = match start {
                    None => 0u64,
                    Some(s) => match eval_const_int(&s.node, &env.consts) {
                        Some(v) if v >= 0 => v as u64,
                        _ => return Some(Binding { sample: base_b.sample, range: SliceRange::unknown() }),
                    },
                };
                let b = match end {
                    None => None,
                    Some(e) => match eval_const_int(&e.node, &env.consts) {
                        Some(v) if v >= 0 => Some(v as u64),
                        _ => return Some(Binding { sample: base_b.sample, range: SliceRange::unknown() }),
                    },
                };
                let range = match (base_b.range.start, base_b.range.end) {
                    (Some(bs), Some(be)) => {
                        let ns = bs.saturating_add(a);
                        let ne = match b {
                            Some(bb) => Some(bs.saturating_add(bb).min(be)),
                            None => Some(be),
                        };
                        SliceRange { start: Some(ns), end: ne }
                    }
                    (Some(bs), None) => {
                        let ns = bs.saturating_add(a);
                        let ne = b.map(|bb| bs.saturating_add(bb));
                        SliceRange { start: Some(ns), end: ne }
                    }
                    _ => SliceRange::unknown(),
                };
                Some(Binding { sample: base_b.sample, range })
            }
            Expr::IfExpr {
                then_expr,
                else_expr,
                ..
            } => {
                let tb = self.binding_of_expr(&then_expr.node, env)?;
                let eb = self.binding_of_expr(&else_expr.node, env)?;
                if tb.sample == eb.sample {
                    Some(Binding {
                        sample: tb.sample,
                        range: tb.range.union(&eb.range),
                    })
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn ct_bindings_of_expr(&self, expr: &Expr, env: &NonceEnv) -> Option<BTreeSet<SampleId>> {
        match expr {
            Expr::Ident(name) => env.ct_bindings.get(name).cloned(),
            Expr::IfExpr {
                then_expr,
                else_expr,
                ..
            } => {
                let a = self.ct_bindings_of_expr(&then_expr.node, env)?;
                let b = self.ct_bindings_of_expr(&else_expr.node, env)?;
                let mut out = a;
                out.extend(b);
                Some(out)
            }
            Expr::Slice { base, .. } | Expr::Field { base, .. } => {
                self.ct_bindings_of_expr(&base.node, env)
            }
            _ => None,
        }
    }

    fn clear_pattern_bindings(pattern: &Pattern, env: &mut NonceEnv) {
        let mut names = Vec::new();
        collect_pattern_idents(pattern, &mut names);
        for n in names {
            env.bindings.remove(&n);
            env.ct_bindings.remove(&n);
        }
    }

    fn bind_pattern_from_expr(
        &mut self,
        pattern: &Pattern,
        expr: &Expr,
        env: &mut NonceEnv,
        _loop_depth: usize,
    ) {
        match pattern {
            Pattern::Ident(name) if name != "_" => {
                if let Some(b) = self.binding_of_expr(expr, env) {
                    env.bindings.insert(name.clone(), b);
                }
                if let Some(ct) = self.ct_bindings_of_expr(expr, env) {
                    env.ct_bindings.insert(name.clone(), ct);
                }
            }
            Pattern::Tuple(ps) => {
                if let Expr::Tuple(es) = expr
                    && es.len() == ps.len()
                {
                    for (p, e) in ps.iter().zip(es.iter()) {
                        self.bind_pattern_from_expr(p, &e.node, env, _loop_depth);
                    }
                    return;
                }
                Self::clear_pattern_bindings(pattern, env);
            }
            Pattern::Constructor { args, .. } => {
                if !args.is_empty() {
                    Self::clear_pattern_bindings(pattern, env);
                }
            }
            Pattern::Ident(_) | Pattern::Wildcard | Pattern::Literal(_) => {}
            Pattern::Index { base, .. } | Pattern::Field { base, .. } => {
                env.bindings.remove(base);
                env.ct_bindings.remove(base);
            }
        }
    }

    fn is_ciphertext_expr_of(&self, expr: &Expr, sample: SampleId, env: &NonceEnv) -> bool {
        match expr {
            Expr::Ident(name) => env
                .ct_bindings
                .get(name)
                .is_some_and(|set| set.contains(&sample)),
            Expr::Slice { base, .. } | Expr::Field { base, .. } => {
                self.is_ciphertext_expr_of(&base.node, sample, env)
            }
            other => {
                let mut ids = BTreeSet::new();
                collect_expr_idents(other, &mut ids);
                ids.iter().any(|id| {
                    env.ct_bindings
                        .get(id)
                        .is_some_and(|set| set.contains(&sample))
                })
            }
        }
    }

    fn expr_mentions_same_sample(&self, expr: &Expr, sample: SampleId, env: &NonceEnv) -> bool {
        let mut ids = BTreeSet::new();
        collect_expr_idents(expr, &mut ids);
        ids.iter().any(|id| {
            env.bindings
                .get(id)
                .is_some_and(|b| b.sample == sample)
        })
    }

    fn consume_otp_mask_binding(
        &mut self,
        binding: Binding,
        other_expr: Option<&Expr>,
        lhs_names: &[String],
        use_span: Span,
        sink_desc: &str,
        loop_depth: usize,
        env: &mut NonceEnv,
    ) {
        // Decrypting a ciphertext produced with this pad is not reuse.
        if let Some(other) = other_expr {
            if self.is_ciphertext_expr_of(other, binding.sample, env) {
                return;
            }
            // Single-expression key whitening (e.g. Even-Mansour `P(x xor k) xor k`).
            if self.expr_mentions_same_sample(other, binding.sample, env) {
                return;
            }
        }
        let other_repr = other_expr.map(format_expr).unwrap_or_default();
        let var_name = match env.samples.get(&binding.sample) {
            Some(i) => i.var_name.clone(),
            None => return,
        };
        let mut emitted = Vec::new();
        if let Some(info) = env.samples.get(&binding.sample) {
            if loop_depth > info.loop_depth {
                emitted.push(format!(
                    "OneTimeMask policy violated: one-time pad sampled outside a loop is reused in '{sink_desc}' inside the loop"
                ));
            } else if let Some((_, prev_pt, prev_range)) = info
                .otp_plaintexts
                .iter()
                .find(|(_, pt, r)| r.overlaps(&binding.range) && pt != &other_repr)
            {
                emitted.push(format!(
                    "OneTimeMask policy violated: one-time pad sampled via `<-$` masks two distinct values ('{prev_pt}' and '{other_repr}') in '{sink_desc}'"
                ));
                let _ = prev_range;
            }
        }
        let op = if sink_desc.to_ascii_lowercase().contains("additive") {
            ReuseOperation::Additive
        } else if sink_desc.to_ascii_lowercase().contains("xor") {
            ReuseOperation::Xor
        } else {
            ReuseOperation::Unknown
        };
        let modulus = env.samples.get(&binding.sample).and_then(|i| i.modulus);
        for reason in emitted {
            self.emit_nonce_reuse(
                &var_name,
                use_span,
                reason,
                ReusePolicy::OneTimeMask,
                op,
                modulus,
            );
        }
        if let Some(info) = env.samples.get_mut(&binding.sample) {
            info.otp_plaintexts
                .push((use_span, other_repr, binding.range));
            for n in lhs_names {
                info.otp_ciphertexts.insert(n.clone());
            }
        }
        for n in lhs_names {
            env.ct_bindings
                .entry(n.clone())
                .or_default()
                .insert(binding.sample);
        }
    }

    fn consume_nonce_binding(
        &mut self,
        binding: Binding,
        use_span: Span,
        sink_desc: &str,
        loop_depth: usize,
        env: &mut NonceEnv,
    ) {
        let var_name = match env.samples.get(&binding.sample) {
            Some(i) => i.var_name.clone(),
            None => return,
        };
        let mut emitted = Vec::new();
        if let Some(info) = env.samples.get(&binding.sample) {
            if loop_depth > info.loop_depth {
                emitted.push(format!(
                    "UniqueNonce policy violated: randomness sampled outside a loop is reused as the nonce/randomness argument in '{sink_desc}' inside the loop"
                ));
            } else if let Some((_, prev_sink, _)) = info
                .sink_uses
                .iter()
                .find(|(_, _, r)| r.overlaps(&binding.range))
            {
                emitted.push(format!(
                    "UniqueNonce policy violated: randomness sampled via `<-$` is reused in '{sink_desc}' (already consumed by '{prev_sink}')"
                ));
            }
        }
        for reason in emitted {
            self.emit_nonce_reuse(
                &var_name,
                use_span,
                reason,
                ReusePolicy::UniqueNonce,
                ReuseOperation::Unknown,
                None,
            );
        }
        if let Some(info) = env.samples.get_mut(&binding.sample) {
            info.sink_uses
                .push((use_span, sink_desc.to_string(), binding.range));
        }
    }

    fn emit_nonce_reuse(
        &mut self,
        var: &str,
        span: Span,
        reason: String,
        policy: ReusePolicy,
        operation: ReuseOperation,
        modulus: Option<u64>,
    ) {
        if let Some(target) = self.current_target.clone() {
            self.findings.push(KeyReuseFinding {
                target,
                in_function: self.current_is_function,
                var_name: var.to_string(),
                policy,
                operation,
                modulus,
                span,
            });
        }
        if self.allow_two_time_pad {
            self.diags.push(
                DiagnosticEnvelope::warning(
                    "W_TYPE_KEY_REUSE_ALLOWED",
                    span,
                    format!(
                        "@allow(two_time_pad) suppressed one-time key/nonce reuse on '{var}': {reason}; the program runs, but any theorem whose game contains this reuse cannot be PROOFED/BAKED with loss 0"
                    ),
                )
                .with_cause(BurnCause::AttackWitness)
                .with_repair(
                    "Remove `@allow(two_time_pad)` and sample a fresh independent randomness value per consumer, or keep this suppression only for teaching/attack demos.",
                ),
            );
        } else {
            self.diags.push(
                DiagnosticEnvelope::error(
                    "E_TYPE_NONCE_REUSE",
                    OvenVerdict::Burnt,
                    span,
                    format!("one-time key/nonce reused on '{var}': {reason}"),
                )
                .with_cause(BurnCause::AttackWitness)
                .with_repair(format!(
                    "The one-time mask / nonce freshness policy requires a distinct sample per consumer: sample a fresh independent randomness value via `{var} <-$ ...` inside the loop or before each encryption/signature/masking call."
                )),
            );
        }
    }

    fn check_expr(
        &mut self,
        expr: &Expr,
        span: Span,
        lhs_names: &[String],
        loop_depth: usize,
        env: &mut NonceEnv,
        scope: &[String],
    ) {
        match expr {
            Expr::Call {
                callee,
                using,
                args,
            } => {
                self.check_expr(&callee.node, callee.span, &[], loop_depth, env, scope);
                for (_, e) in using {
                    self.check_expr(&e.node, e.span, &[], loop_depth, env, scope);
                }
                for a in args {
                    self.check_expr(&a.value.node, a.value.span, &[], loop_depth, env, scope);
                }

                if is_xor_bytes_call(&callee.node) && args.len() == 2 {
                    let a0 = &args[0].value;
                    let a1 = &args[1].value;
                    if let Some(b0) = self.binding_of_expr(&a0.node, env) {
                        self.consume_otp_mask_binding(
                            b0,
                            Some(&a1.node),
                            lhs_names,
                            span,
                            "xor_bytes",
                            loop_depth,
                            env,
                        );
                    }
                    if let Some(b1) = self.binding_of_expr(&a1.node, env) {
                        self.consume_otp_mask_binding(
                            b1,
                            Some(&a0.node),
                            lhs_names,
                            span,
                            "xor_bytes",
                            loop_depth,
                            env,
                        );
                    }
                    return;
                }

                // User / self-hosted callable policy summary from flow.rs.
                if let Some((callee_name, role, data_param, params, param_flows)) = self
                    .flow
                    .resolve_callee(&callee.node, scope)
                    .map(|(name, sum)| {
                        (
                            name.to_string(),
                            sum.role,
                            sum.data_param,
                            sum.params.clone(),
                            sum.param_flows.clone(),
                        )
                    })
                {
                    let mapping =
                        crate::flow::map_call_args_to_params(&callee.node, args, &params);
                    let arg_for_param = |pidx: usize| -> Option<usize> {
                        mapping
                            .iter()
                            .find_map(|(ai, pi)| (*pi == pidx).then_some(*ai))
                    };
                    for (arg_idx, pidx) in &mapping {
                        let pf = &param_flows[*pidx];
                        let Some(arg) = args.get(*arg_idx) else { continue };
                        if let Some(binding) = self.binding_of_expr(&arg.value.node, env) {
                            match pf.policy() {
                                ParamPolicy::OneTimeMask => {
                                    let data_idx = data_param
                                        .filter(|d| *d != *pidx)
                                        .and_then(arg_for_param)
                                        .or_else(|| {
                                            mapping
                                                .iter()
                                                .find_map(|(ai, pi)| (*pi != *pidx).then_some(*ai))
                                        });
                                    let other_expr = data_idx
                                        .and_then(|i| args.get(i))
                                        .map(|a| &a.value.node);
                                    let sink = format!(
                                        "{} -> {}",
                                        callee_name,
                                        pf.mask_sink.as_deref().unwrap_or("mask")
                                    );
                                    self.consume_otp_mask_binding(
                                        binding,
                                        other_expr,
                                        lhs_names,
                                        span,
                                        &sink,
                                        loop_depth,
                                        env,
                                    );
                                }
                                ParamPolicy::UniqueNonce => {
                                    let sink = format!(
                                        "{} -> {}",
                                        callee_name,
                                        pf.nonce_sink.as_deref().unwrap_or("nonce")
                                    );
                                    self.consume_nonce_binding(
                                        binding, span, &sink, loop_depth, env,
                                    );
                                }
                                ParamPolicy::Reusable => {}
                            }
                        }
                    }
                    let _ = role;
                    return;
                }

                // Primitive stdlib call: StreamOtp key mapping + nonce/IV slot.
                if let Some((info, method, owner_path)) = resolve_primitive_callee(&callee.node) {
                    if info.caps.contains(&CapTag::StreamOtp) {
                        let spec = crate::stdlib_api::lookup_arg_order(&format!(
                            "{}.{}",
                            info.name, method
                        ));
                        let key_idx = args
                            .iter()
                            .enumerate()
                            .find_map(|(i, a)| {
                                let name = a
                                    .name
                                    .as_deref()
                                    .or_else(|| spec.and_then(|s| s.params.get(i).copied()));
                                name.is_some_and(|n| matches!(n, "key" | "k" | "pad"))
                                    .then_some(i)
                            })
                            .unwrap_or(0);
                        if let Some(arg) = args.get(key_idx) {
                            if let Some(binding) = self.binding_of_expr(&arg.value.node, env) {
                                let other_idx = (0..args.len()).find(|i| *i != key_idx);
                                let other_expr = other_idx
                                    .and_then(|i| args.get(i))
                                    .map(|a| &a.value.node);
                                let sink = format!("{} -> StreamOtp", info.name);
                                self.consume_otp_mask_binding(
                                    binding,
                                    other_expr,
                                    lhs_names,
                                    span,
                                    &sink,
                                    loop_depth,
                                    env,
                                );
                            }
                        }
                    }
                    if let Some((nonce_arg, sink_desc)) =
                        select_nonce_arg_expr(&callee.node, args)
                    {
                        if let Some(binding) = self.binding_of_expr(&nonce_arg.node, env) {
                            self.consume_nonce_binding(
                                binding,
                                nonce_arg.span,
                                &sink_desc,
                                loop_depth,
                                env,
                            );
                        }
                    }
                    let _ = owner_path;
                    return;
                }

                // Fallback for unresolved call whose callee matches a nonce sink name:
                // new code calls are covered by flow summaries; this preserves existing
                // stdlib/dynamic sink recognition.
                if let Some((nonce_arg, sink_desc)) = select_nonce_arg_expr(&callee.node, args) {
                    if let Some(binding) = self.binding_of_expr(&nonce_arg.node, env) {
                        self.consume_nonce_binding(
                            binding,
                            nonce_arg.span,
                            &sink_desc,
                            loop_depth,
                            env,
                        );
                    }
                }
            }
            Expr::Binary { op, lhs, rhs } => {
                self.check_expr(&lhs.node, lhs.span, lhs_names, loop_depth, env, scope);
                self.check_expr(&rhs.node, rhs.span, &[], loop_depth, env, scope);
                if matches!(op, BinOp::Xor) {
                    if let Some(b) = self.binding_of_expr(&lhs.node, env) {
                        self.consume_otp_mask_binding(
                            b,
                            Some(&rhs.node),
                            lhs_names,
                            span,
                            "xor",
                            loop_depth,
                            env,
                        );
                    }
                    if let Some(b) = self.binding_of_expr(&rhs.node, env) {
                        self.consume_otp_mask_binding(
                            b,
                            Some(&lhs.node),
                            lhs_names,
                            span,
                            "xor",
                            loop_depth,
                            env,
                        );
                    }
                } else if matches!(op, BinOp::Add | BinOp::Sub)
                    && !expr_is_multiplicative(&lhs.node)
                    && !expr_is_multiplicative(&rhs.node)
                {
                    if let Some(b) = self.binding_of_expr(&lhs.node, env) {
                        self.consume_otp_mask_binding(
                            b,
                            Some(&rhs.node),
                            lhs_names,
                            span,
                            "additive mask",
                            loop_depth,
                            env,
                        );
                    }
                    if let Some(b) = self.binding_of_expr(&rhs.node, env) {
                        self.consume_otp_mask_binding(
                            b,
                            Some(&lhs.node),
                            lhs_names,
                            span,
                            "additive mask",
                            loop_depth,
                            env,
                        );
                    }
                }
            }
            Expr::Unary { expr: inner, .. }
            | Expr::InlineSample(inner)
            | Expr::Card(inner)
            | Expr::Prob(inner) => {
                self.check_expr(&inner.node, inner.span, lhs_names, loop_depth, env, scope);
            }
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
                for x in xs {
                    self.check_expr(&x.node, x.span, &[], loop_depth, env, scope);
                }
            }
            Expr::Map(entries) => {
                for (k, v) in entries {
                    self.check_expr(&k.node, k.span, &[], loop_depth, env, scope);
                    self.check_expr(&v.node, v.span, &[], loop_depth, env, scope);
                }
            }
            Expr::ListComp {
                elem,
                var,
                iter,
                filter,
            }
            | Expr::SetComp {
                elem,
                var,
                iter,
                filter,
            } => {
                self.check_expr(&iter.node, iter.span, &[], loop_depth, env, scope);
                let mut body_env = env.clone();
                let mut bound = Vec::new();
                collect_pattern_idents(var, &mut bound);
                for v in bound {
                    body_env.bindings.remove(&v);
                    body_env.ct_bindings.remove(&v);
                }
                self.check_expr(
                    &elem.node,
                    elem.span,
                    &[],
                    loop_depth + 1,
                    &mut body_env,
                    scope,
                );
                if let Some(f) = filter {
                    self.check_expr(
                        &f.node,
                        f.span,
                        &[],
                        loop_depth + 1,
                        &mut body_env,
                        scope,
                    );
                }
                env.absorb_uses_from(&body_env);
            }
            Expr::Lambda { params, body } => {
                let mut body_env = env.clone();
                for p in params {
                    body_env.bindings.remove(&p.name);
                    body_env.ct_bindings.remove(&p.name);
                }
                match body {
                    LambdaBody::Expr(e) => {
                        self.check_expr(
                            &e.node,
                            e.span,
                            &[],
                            loop_depth + 1,
                            &mut body_env,
                            scope,
                        );
                    }
                    LambdaBody::Block(stmts) => {
                        self.check_stmts(stmts, loop_depth + 1, &mut body_env, scope);
                    }
                }
                env.absorb_uses_from(&body_env);
            }
            Expr::Field { base, .. } => {
                self.check_expr(&base.node, base.span, &[], loop_depth, env, scope);
            }
            Expr::Index { base, index } => {
                self.check_expr(&base.node, base.span, &[], loop_depth, env, scope);
                self.check_expr(&index.node, index.span, &[], loop_depth, env, scope);
            }
            Expr::Slice { base, start, end } => {
                self.check_expr(&base.node, base.span, &[], loop_depth, env, scope);
                if let Some(s) = start {
                    self.check_expr(&s.node, s.span, &[], loop_depth, env, scope);
                }
                if let Some(e) = end {
                    self.check_expr(&e.node, e.span, &[], loop_depth, env, scope);
                }
            }
            Expr::Range { start, end, .. } => {
                self.check_expr(&start.node, start.span, &[], loop_depth, env, scope);
                self.check_expr(&end.node, end.span, &[], loop_depth, env, scope);
            }
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                self.check_expr(&cond.node, cond.span, &[], loop_depth, env, scope);
                let mut te = env.clone();
                self.check_expr(
                    &then_expr.node,
                    then_expr.span,
                    lhs_names,
                    loop_depth,
                    &mut te,
                    scope,
                );
                let mut ee = env.clone();
                self.check_expr(
                    &else_expr.node,
                    else_expr.span,
                    lhs_names,
                    loop_depth,
                    &mut ee,
                    scope,
                );
                env.merge_branches(&te, &ee);
            }
            Expr::Realizes { proto, func } => {
                self.check_expr(&proto.node, proto.span, &[], loop_depth, env, scope);
                self.check_expr(&func.node, func.span, &[], loop_depth, env, scope);
            }
            Expr::Indiff {
                construction,
                ideal,
                simulator,
            } => {
                self.check_expr(&construction.node, construction.span, &[], loop_depth, env, scope);
                self.check_expr(&ideal.node, ideal.span, &[], loop_depth, env, scope);
                if let Some(s) = simulator {
                    self.check_expr(&s.node, s.span, &[], loop_depth, env, scope);
                }
            }
            _ => {}
        }
    }
}

fn expr_is_multiplicative(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Binary {
            op: BinOp::Mul | BinOp::Div | BinOp::ClMul | BinOp::Pow,
            ..
        }
    )
}

fn callee_dotted_path(expr: &Expr) -> Option<Vec<String>> {
    match expr {
        Expr::Ident(s) => Some(vec![s.clone()]),
        Expr::Field { base, field } => {
            let mut p = callee_dotted_path(&base.node)?;
            p.push(field.clone());
            Some(p)
        }
        _ => None,
    }
}

fn callee_leaf_name(callee: &Expr) -> Option<String> {
    callee_dotted_path(callee)?.last().cloned()
}

fn is_xor_bytes_call(callee: &Expr) -> bool {
    callee_leaf_name(callee).as_deref() == Some("xor_bytes")
}

fn resolve_primitive_callee(
    callee: &Expr,
) -> Option<(&'static crate::primitives::PrimitiveInfo, String, Vec<String>)> {
    let path = callee_dotted_path(callee)?;
    if path.len() < 2 {
        // Bare function primitive (e.g. HMAC_SHA256) has no nonce/StreamOtp method slot.
        let info = lookup_primitive_or_alias(&path[0])?;
        return Some((info, String::new(), path));
    }
    let method = path.last().cloned().unwrap_or_default();
    let owner = path[..path.len() - 1].join(".");
    let info = lookup_primitive_or_alias(&owner)?;
    Some((info, method, path))
}

fn file_allows_two_time_pad(source: &str) -> bool {
    let mut seen_decl = false;
    for raw in source.lines() {
        let trimmed = raw.trim();
        if trimmed.is_empty() || trimmed.starts_with("//") {
            continue;
        }
        if !seen_decl
            && (trimmed.starts_with("@allow(") || trimmed.starts_with("[allow("))
            && trimmed.contains("two_time_pad")
        {
            return true;
        }
        if trimmed.starts_with("level ")
            || trimmed.starts_with("import ")
            || trimmed.starts_with("module ")
            || trimmed.starts_with("fn ")
            || trimmed.starts_with("scheme ")
            || trimmed.starts_with("protocol ")
            || trimmed.starts_with("game ")
            || trimmed.starts_with("theorem ")
            || trimmed.starts_with("lemma ")
        {
            seen_decl = true;
        }
    }
    false
}

fn has_allow_two_time_pad(attrs: &[proofoven_syntax::Attr]) -> bool {
    attrs.iter().any(|a| {
        a.name == "allow"
            && a.args.iter().any(|arg| {
                arg.name.is_none()
                    && matches!(
                        &arg.value.node,
                        Expr::Ident(s) | Expr::Str(s) if s == "two_time_pad"
                    )
            })
    })
}

fn select_nonce_arg_expr<'a>(
    callee: &Expr,
    args: &'a [CallArg],
) -> Option<(&'a Spanned<Expr>, String)> {
    let (receiver_opt, leaf) = match callee {
        Expr::Field { base, field } => {
            let recv = match &base.node {
                Expr::Ident(id) => Some(id.as_str()),
                Expr::Field { field: f, .. } => Some(f.as_str()),
                _ => None,
            };
            (recv, field.as_str())
        }
        Expr::Ident(name) => (None, name.as_str()),
        _ => return None,
    };

    let leaf_lower = leaf.to_ascii_lowercase();
    let recv_lower = receiver_opt.map(|r| r.to_ascii_lowercase());
    let sink_name = match receiver_opt {
        Some(r) => format!("{r}.{leaf}"),
        None => leaf.to_string(),
    };

    let is_enc = matches!(
        leaf_lower.as_str(),
        "encrypt"
            | "enc"
            | "seal"
            | "aead_enc"
            | "aead_encrypt"
            | "aes_gcm_enc"
            | "aes_ctr_enc"
            | "chacha20_encrypt"
            | "chacha20_poly1305_encrypt"
            | "ascon_encrypt"
            | "salsa20_encrypt"
    );
    if is_enc {
        for a in args {
            if let Some(name) = &a.name {
                let nl = name.to_ascii_lowercase();
                if matches!(nl.as_str(), "nonce" | "iv" | "n" | "r" | "rand" | "randomness") {
                    return Some((&a.value, sink_name));
                }
            }
        }
        let is_no_explicit_nonce = recv_lower.as_deref().is_some_and(|r| {
            r.contains("broadcast")
                || r == "abe"
                || r.contains("traitor")
                || r == "ipfe"
        });
        if is_no_explicit_nonce {
            return None;
        }
        let is_pt_key_iv = recv_lower.as_deref().is_some_and(|r| {
            r.contains("aes_ctr")
                || r.contains("aes_cbc")
                || r.contains("aes_cfb")
                || r.contains("aes_ofb")
        });
        if is_pt_key_iv {
            if args.len() >= 3 {
                return Some((&args[2].value, sink_name));
            }
            return None;
        }
        let is_pke = recv_lower.as_deref().is_some_and(|r| {
            r.contains("elgamal")
                || r.contains("paillier")
                || r.contains("rsa")
                || r.contains("pke")
                || r.contains("kyber")
                || r.contains("mlkem")
                || r.contains("lwe")
        });
        if is_pke {
            if args.len() >= 3 {
                return Some((&args[2].value, sink_name));
            }
            return None;
        }
        if args.len() >= 3 {
            return Some((&args[1].value, sink_name));
        }
        return None;
    }

    let is_sign = matches!(
        leaf_lower.as_str(),
        "sign" | "sign_with_nonce" | "ecdsa_sign" | "schnorr_sign" | "dsa_sign" | "pre_sign"
    );
    if is_sign {
        for a in args {
            if let Some(name) = &a.name {
                let nl = name.to_ascii_lowercase();
                if matches!(nl.as_str(), "k" | "nonce" | "r" | "rand" | "randomness") {
                    return Some((&a.value, sink_name));
                }
            }
        }
        if args.len() >= 3 {
            return Some((&args[2].value, sink_name));
        }
        return None;
    }

    if matches!(leaf_lower.as_str(), "commit" | "pedersen_commit") {
        for a in args {
            if let Some(name) = &a.name {
                let nl = name.to_ascii_lowercase();
                if matches!(nl.as_str(), "r" | "rand" | "blind" | "opening" | "nonce") {
                    return Some((&a.value, sink_name));
                }
            }
        }
        if args.len() >= 2 {
            return Some((&args[1].value, sink_name));
        }
        return None;
    }
    let _ = span_unused();
    None
}

fn span_unused() -> Span {
    Span::new(0, 0, 0, 0)
}
