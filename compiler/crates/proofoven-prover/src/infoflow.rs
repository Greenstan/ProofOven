use proofoven_ir::schemes::{canonical_method_role, SchemeKind};
use proofoven_ir::TypedIr;
use proofoven_syntax::{
    Attr, BinOp, CallArg, Expr, LambdaBody, Param, Pattern, ProtoStmt, SourceFile, Span, Spanned,
    Stmt, TopDecl, TypeArg, TypeExpr,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

const MAX_SUMMARY_CALL_DEPTH: usize = 8;
const MAX_LOOP_FIXPOINT_ITERS: usize = 4;

/// Owl-style information-flow security label.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Label {
    Public,
    Secret,
    Declassified,
}

/// Diagnostic finding emitted when a `Secret` value flows to a public sink
/// without cryptographic hiding or explicit `declassify(...)`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InfoFlowFinding {
    pub code: String,
    pub protocol: String,
    pub variable: String,
    pub sink: String,
    pub message: String,
    pub repair_hint: String,
    #[serde(default)]
    pub span: Span,
}

/// Summary report returned by the fast information-flow pre-pass.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InfoFlowReport {
    pub ok: bool,
    pub secret_vars: Vec<String>,
    pub declassified_vars: Vec<String>,
    pub findings: Vec<InfoFlowFinding>,
}

/// Fast `Owl`-style information-flow pre-pass (`< 1 ms` typical).
///
/// Tracks `Secret` inputs, structurally inferred key/exponent parameters,
/// private witnesses, freshly sampled coins, implicit control-flow (`pc`)
/// dependencies, and interprocedural user `fn` / `scheme` method summaries
/// through protocol rounds and `zk_tx` blocks. Taint is removed only when
/// values are genuinely hidden by a canonical cryptographic primitive,
/// group exponentiation, one-time pad masking, or explicit `declassify(...)`,
/// and `E_INFOFLOW_SECRET_LEAK` is flagged with exact source spans on leaks
/// to `send`, `output`, or `leak` sinks.
pub fn check_infoflow(source: &SourceFile, ir: &TypedIr) -> InfoFlowReport {
    let mut analyzer = InfoFlowAnalyzer::default();
    for scheme in &ir.schemes {
        if let Some(kind) = scheme.effective_kind {
            analyzer
                .schemes
                .insert(scheme.qualified_name.clone(), SchemeMeta { kind });
        }
    }

    // Index all user-defined functions, scheme methods, and scheme declarations
    // before analyzing any protocol or function body.
    analyzer.index_top_decls(&source.items, &[]);

    // Seed any ZkTx private witnesses recorded in TypedIr.
    for zk in &ir.zktx_items {
        for wit in &zk.private_witnesses {
            analyzer.secret_vars.insert(wit.clone());
        }
    }

    analyzer.visit_top_decls(&source.items);

    InfoFlowReport {
        ok: analyzer.findings.is_empty(),
        secret_vars: analyzer.secret_vars.into_iter().collect(),
        declassified_vars: analyzer.declassified_vars.into_iter().collect(),
        findings: analyzer.findings,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum FlowVal {
    Scalar(Label, Option<String>),
    Tuple(Vec<FlowVal>),
}

impl FlowVal {
    fn public() -> Self {
        Self::Scalar(Label::Public, None)
    }

    fn secret(origin: Option<String>) -> Self {
        Self::Scalar(Label::Secret, origin)
    }

    fn declassified(origin: Option<String>) -> Self {
        Self::Scalar(Label::Declassified, origin)
    }

    fn label(&self) -> Label {
        match self {
            Self::Scalar(lbl, _) => *lbl,
            Self::Tuple(elems) => elems
                .iter()
                .fold(Label::Public, |acc, el| join_label(acc, el.label())),
        }
    }

    fn secret_origin(&self) -> Option<&str> {
        match self {
            Self::Scalar(Label::Secret, origin) => origin.as_deref(),
            Self::Scalar(_, _) => None,
            Self::Tuple(elems) => elems.iter().find_map(Self::secret_origin),
        }
    }

    fn any_origin(&self) -> Option<&str> {
        self.secret_origin().or_else(|| match self {
            Self::Scalar(_, origin) => origin.as_deref(),
            Self::Tuple(elems) => elems.iter().find_map(Self::any_origin),
        })
    }

    fn join(a: &Self, b: &Self) -> Self {
        match (a, b) {
            (Self::Tuple(xs), Self::Tuple(ys)) if xs.len() == ys.len() => Self::Tuple(
                xs.iter()
                    .zip(ys.iter())
                    .map(|(x, y)| Self::join(x, y))
                    .collect(),
            ),
            _ => {
                let la = a.label();
                let lb = b.label();
                let lbl = join_label(la, lb);
                let origin = match lbl {
                    Label::Secret => a
                        .secret_origin()
                        .or_else(|| b.secret_origin())
                        .map(str::to_string),
                    Label::Declassified => a
                        .any_origin()
                        .or_else(|| b.any_origin())
                        .map(str::to_string),
                    Label::Public => None,
                };
                Self::Scalar(lbl, origin)
            }
        }
    }

    fn apply_pc(&self, pc: Label, pc_origin: Option<&str>) -> Self {
        if pc != Label::Secret {
            return self.clone();
        }
        match self {
            Self::Scalar(Label::Secret, Some(orig)) => Self::Scalar(Label::Secret, Some(orig.clone())),
            Self::Scalar(_, _) => Self::Scalar(Label::Secret, pc_origin.map(str::to_string)),
            Self::Tuple(elems) => Self::Tuple(
                elems
                    .iter()
                    .map(|el| el.apply_pc(pc, pc_origin))
                    .collect(),
            ),
        }
    }

    fn as_scalar(&self) -> Self {
        let lbl = self.label();
        let origin = match lbl {
            Label::Secret => self.secret_origin().map(str::to_string),
            Label::Declassified => self.any_origin().map(str::to_string),
            Label::Public => None,
        };
        Self::Scalar(lbl, origin)
    }

    fn cache_key(&self) -> LabelKey {
        match self {
            Self::Scalar(lbl, _) => LabelKey::Scalar(*lbl),
            Self::Tuple(elems) => LabelKey::Tuple(elems.iter().map(Self::cache_key).collect()),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum LabelKey {
    Scalar(Label),
    Tuple(Vec<LabelKey>),
}

#[derive(Debug, Clone)]
struct UserFnDef {
    params: Vec<Param>,
    body: Vec<Spanned<Stmt>>,
    module_scope: Vec<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct SchemeMeta {
    kind: SchemeKind,
}

#[derive(Clone, Copy)]
struct PcState<'a> {
    label: Label,
    origin: Option<&'a str>,
}

impl<'a> PcState<'a> {
    const PUBLIC: Self = Self {
        label: Label::Public,
        origin: None,
    };

    fn is_secret(self) -> bool {
        self.label == Label::Secret
    }
}

struct OwnedPc {
    label: Label,
    origin: Option<String>,
}

impl OwnedPc {
    fn from_pc(pc: PcState<'_>) -> Self {
        Self {
            label: pc.label,
            origin: pc.origin.map(str::to_string),
        }
    }

    fn as_ref(&self) -> PcState<'_> {
        PcState {
            label: self.label,
            origin: self.origin.as_deref(),
        }
    }

    fn is_secret(&self) -> bool {
        self.label == Label::Secret
    }
}

#[derive(Debug, Clone)]
struct ClosureDef {
    params: Vec<Param>,
    body: LambdaBody,
    captured_env: ScopeEnv,
    module_scope: Vec<String>,
}

struct BlockOutcome {
    terminated: bool,
    term_pc: Option<OwnedPc>,
}

impl BlockOutcome {
    fn normal() -> Self {
        Self {
            terminated: false,
            term_pc: None,
        }
    }
}

#[derive(Default)]
struct InfoFlowAnalyzer {
    secret_vars: BTreeSet<String>,
    declassified_vars: BTreeSet<String>,
    findings: Vec<InfoFlowFinding>,
    seen_findings: BTreeSet<(String, String, String, String, usize, usize)>,
    schemes: BTreeMap<String, SchemeMeta>,
    declared_algebras: BTreeSet<String>,
    imported_std_names: BTreeSet<String>,
    user_fns: BTreeMap<String, UserFnDef>,
    fn_has_effects: BTreeSet<String>,
    user_schemes: BTreeSet<String>,
    user_scheme_short_names: BTreeSet<String>,
    closure_defs: Vec<ClosureDef>,
    module_stack: Vec<String>,
    call_stack: Vec<String>,
    closure_call_stack: Vec<usize>,
    summary_cache: BTreeMap<(String, Vec<(LabelKey, bool)>), FlowVal>,
    stmt_consumed_masks: BTreeSet<String>,
    active_protocol: Option<String>,
    emit_effects: bool,
    hit_cycle_or_limit: bool,
    return_acc: Option<FlowVal>,
}

#[derive(Debug, Default, Clone, PartialEq, Eq)]
struct ScopeEnv {
    labels: BTreeMap<String, FlowVal>,
    /// Variables freshly sampled via `<-$` (eligible as single-use one-time pad / additive blinding masks).
    fresh_masks: BTreeSet<String>,
    /// Variables statically known to hold zero (disqualifies vacuous OTP / additive masking).
    known_zero: BTreeSet<String>,
    /// Variables locally bound or passed as parameters (blocks bare-name builtin/generator fallback).
    locally_bound: BTreeSet<String>,
    /// Group-typed parameters (e.g. `G: PrimeOrderGroup`) that have not been reassigned.
    group_owners: BTreeSet<String>,
    /// Generator-typed parameters that have not been reassigned.
    group_generators: BTreeSet<String>,
    /// Local/param scheme instances originating from `std.*` or canonical crypto namespaces.
    trusted_crypto_owners: BTreeSet<String>,
    /// Lexical closure definitions bound to local variables or parameters.
    closures: BTreeMap<String, usize>,
}

impl ScopeEnv {
    fn set(&mut self, name: impl Into<String>, val: FlowVal) {
        self.labels.insert(name.into(), val);
    }

    fn set_overwrite(&mut self, name: impl Into<String>, val: FlowVal) {
        let name = name.into();
        self.fresh_masks.remove(&name);
        self.known_zero.remove(&name);
        self.group_owners.remove(&name);
        self.group_generators.remove(&name);
        self.trusted_crypto_owners.remove(&name);
        self.closures.remove(&name);
        self.locally_bound.insert(name.clone());
        self.labels.insert(name, val);
    }

    fn get(&self, name: &str) -> Option<&FlowVal> {
        self.labels.get(name)
    }

    fn get_label(&self, name: &str) -> Option<Label> {
        self.labels.get(name).map(FlowVal::label)
    }
}

impl InfoFlowAnalyzer {
    fn index_top_decls(&mut self, decls: &[Spanned<TopDecl>], prefix: &[String]) {
        for item in decls {
            match &item.node {
                TopDecl::Import(items) => {
                    for imp in items {
                        if imp.path.first().map(String::as_str) == Some("std") {
                            if imp.group.is_empty() {
                                if let Some(alias) = &imp.alias {
                                    self.imported_std_names.insert(alias.clone());
                                } else if let Some(last) = imp.path.last() {
                                    self.imported_std_names.insert(last.clone());
                                }
                            } else {
                                for g in &imp.group {
                                    self.imported_std_names.insert(g.clone());
                                }
                            }
                        }
                    }
                }
                TopDecl::Module { name, body, .. } => {
                    let mut next = prefix.to_vec();
                    next.push(name.clone());
                    self.index_top_decls(body, &next);
                }
                TopDecl::Algebra { name, body, .. } => {
                    let mut next = prefix.to_vec();
                    next.push(name.clone());
                    self.declared_algebras.insert(next.join("."));
                    self.declared_algebras.insert(name.clone());
                    self.index_top_decls(body, &next);
                }
                TopDecl::Scheme {
                    name, kinds, body, ..
                } => {
                    let mut next = prefix.to_vec();
                    next.push(name.clone());
                    let qname = next.join(".");
                    self.user_schemes.insert(qname.clone());
                    self.user_scheme_short_names.insert(name.clone());
                    if !self.schemes.contains_key(&qname) {
                        if let Some(kind) = kinds.iter().find_map(|k| parse_scheme_kind(k)) {
                            self.schemes.insert(qname, SchemeMeta { kind });
                        }
                    }
                    self.index_top_decls(body, &next);
                }
                TopDecl::Impl { path, body, .. } => {
                    let mut next = prefix.to_vec();
                    next.extend(path.iter().cloned());
                    self.index_top_decls(body, &next);
                }
                TopDecl::Fn {
                    name, params, body, ..
                } => {
                    let mut full = prefix.to_vec();
                    full.push(name.clone());
                    let qname = full.join(".");
                    self.user_fns.insert(
                        qname,
                        UserFnDef {
                            params: params.clone(),
                            body: body.clone(),
                            module_scope: prefix.to_vec(),
                        },
                    );
                }
                _ => {}
            }
        }
    }

    fn compute_fn_effects(&mut self) {
        let keys: Vec<String> = self.user_fns.keys().cloned().collect();
        let mut callees_by_fn: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for key in &keys {
            let def = &self.user_fns[key];
            let param_names: BTreeSet<String> = def.params.iter().map(|p| p.name.clone()).collect();
            let mut has_direct = false;
            let mut callees = Vec::new();
            self.scan_fn_effects_stmts(&def.body, &def.module_scope, &param_names, &mut has_direct, &mut callees);
            if has_direct {
                self.fn_has_effects.insert(key.clone());
            }
            callees_by_fn.insert(key.clone(), callees);
        }
        loop {
            let mut changed = false;
            for key in &keys {
                if self.fn_has_effects.contains(key) {
                    continue;
                }
                if callees_by_fn[key]
                    .iter()
                    .any(|callee| self.fn_has_effects.contains(callee))
                {
                    self.fn_has_effects.insert(key.clone());
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }

    fn scan_fn_effects_stmts(
        &self,
        stmts: &[Spanned<Stmt>],
        scope: &[String],
        params: &BTreeSet<String>,
        has_direct: &mut bool,
        callees: &mut Vec<String>,
    ) {
        for s in stmts {
            match &s.node {
                Stmt::Output(_) | Stmt::Send { .. } | Stmt::Leak(_) => {
                    *has_direct = true;
                }
                Stmt::Assign { value, .. }
                | Stmt::Sample { dist: value, .. }
                | Stmt::Recv { source: value, .. }
                | Stmt::Yield(value)
                | Stmt::StepRound { round: value }
                | Stmt::Expr(value) => {
                    self.scan_fn_effects_expr(&value.node, scope, params, has_direct, callees);
                }
                Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                    self.scan_fn_effects_expr(&cond.node, scope, params, has_direct, callees);
                }
                Stmt::Print(es) | Stmt::Log(es) => {
                    for e in es {
                        self.scan_fn_effects_expr(&e.node, scope, params, has_direct, callees);
                    }
                }
                Stmt::Deliver { msg, .. } => {
                    self.scan_fn_effects_expr(&msg.node, scope, params, has_direct, callees);
                }
                Stmt::Plot { args } => {
                    for a in args {
                        self.scan_fn_effects_expr(&a.value.node, scope, params, has_direct, callees);
                    }
                }
                Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                    self.scan_fn_effects_expr(&e.node, scope, params, has_direct, callees);
                }
                Stmt::For { iter, body, .. } => {
                    self.scan_fn_effects_expr(&iter.node, scope, params, has_direct, callees);
                    self.scan_fn_effects_stmts(body, scope, params, has_direct, callees);
                }
                Stmt::While {
                    cond,
                    expected_iters,
                    body,
                } => {
                    self.scan_fn_effects_expr(&cond.node, scope, params, has_direct, callees);
                    if let Some(ei) = expected_iters {
                        self.scan_fn_effects_expr(&ei.node, scope, params, has_direct, callees);
                    }
                    self.scan_fn_effects_stmts(body, scope, params, has_direct, callees);
                }
                Stmt::Loop { body } => {
                    self.scan_fn_effects_stmts(body, scope, params, has_direct, callees);
                }
                Stmt::If {
                    cond,
                    then_branch,
                    else_branch,
                } => {
                    self.scan_fn_effects_expr(&cond.node, scope, params, has_direct, callees);
                    self.scan_fn_effects_stmts(then_branch, scope, params, has_direct, callees);
                    if let Some(eb) = else_branch {
                        self.scan_fn_effects_stmts(eb, scope, params, has_direct, callees);
                    }
                }
                Stmt::Match { scrutinee, arms } => {
                    self.scan_fn_effects_expr(&scrutinee.node, scope, params, has_direct, callees);
                    for (_, arm_body) in arms {
                        self.scan_fn_effects_stmts(arm_body, scope, params, has_direct, callees);
                    }
                }
                Stmt::Time { expr, iters, .. } => {
                    self.scan_fn_effects_expr(&expr.node, scope, params, has_direct, callees);
                    if let Some(it) = iters {
                        self.scan_fn_effects_expr(&it.node, scope, params, has_direct, callees);
                    }
                }
                Stmt::BigO { target, vary } => {
                    self.scan_fn_effects_expr(&target.node, scope, params, has_direct, callees);
                    for (_, v) in vary {
                        self.scan_fn_effects_expr(&v.node, scope, params, has_direct, callees);
                    }
                }
                Stmt::Return(None) | Stmt::Abort(_) | Stmt::Break(None) | Stmt::Continue => {}
            }
        }
    }

    fn scan_fn_effects_expr(
        &self,
        expr: &Expr,
        scope: &[String],
        params: &BTreeSet<String>,
        has_direct: &mut bool,
        callees: &mut Vec<String>,
    ) {
        match expr {
            Expr::Call { callee, args, .. } => {
                if let Expr::Ident(name) = &callee.node {
                    if params.contains(name) {
                        *has_direct = true;
                    }
                }
                if matches!(callee.node, Expr::Lambda { .. }) {
                    *has_direct = true;
                }
                if let Some(target) = self.resolve_user_fn(&callee.node, scope) {
                    callees.push(target);
                }
                self.scan_fn_effects_expr(&callee.node, scope, params, has_direct, callees);
                for a in args {
                    self.scan_fn_effects_expr(&a.value.node, scope, params, has_direct, callees);
                }
            }
            Expr::Unary { expr: inner, .. }
            | Expr::Card(inner)
            | Expr::Prob(inner)
            | Expr::InlineSample(inner) => {
                self.scan_fn_effects_expr(&inner.node, scope, params, has_direct, callees);
            }
            Expr::Binary { lhs, rhs, .. } => {
                self.scan_fn_effects_expr(&lhs.node, scope, params, has_direct, callees);
                self.scan_fn_effects_expr(&rhs.node, scope, params, has_direct, callees);
            }
            Expr::Field { base, .. } => {
                self.scan_fn_effects_expr(&base.node, scope, params, has_direct, callees);
            }
            Expr::Index { base, index } => {
                self.scan_fn_effects_expr(&base.node, scope, params, has_direct, callees);
                self.scan_fn_effects_expr(&index.node, scope, params, has_direct, callees);
            }
            Expr::Slice { base, start, end } => {
                self.scan_fn_effects_expr(&base.node, scope, params, has_direct, callees);
                if let Some(s) = start {
                    self.scan_fn_effects_expr(&s.node, scope, params, has_direct, callees);
                }
                if let Some(e) = end {
                    self.scan_fn_effects_expr(&e.node, scope, params, has_direct, callees);
                }
            }
            Expr::Range { start, end, .. } => {
                self.scan_fn_effects_expr(&start.node, scope, params, has_direct, callees);
                self.scan_fn_effects_expr(&end.node, scope, params, has_direct, callees);
            }
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
                for x in xs {
                    self.scan_fn_effects_expr(&x.node, scope, params, has_direct, callees);
                }
            }
            Expr::Map(entries) => {
                for (k, v) in entries {
                    self.scan_fn_effects_expr(&k.node, scope, params, has_direct, callees);
                    self.scan_fn_effects_expr(&v.node, scope, params, has_direct, callees);
                }
            }
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                self.scan_fn_effects_expr(&cond.node, scope, params, has_direct, callees);
                self.scan_fn_effects_expr(&then_expr.node, scope, params, has_direct, callees);
                self.scan_fn_effects_expr(&else_expr.node, scope, params, has_direct, callees);
            }
            Expr::ListComp {
                elem, iter, filter, ..
            }
            | Expr::SetComp {
                elem, iter, filter, ..
            } => {
                self.scan_fn_effects_expr(&elem.node, scope, params, has_direct, callees);
                self.scan_fn_effects_expr(&iter.node, scope, params, has_direct, callees);
                if let Some(f) = filter {
                    self.scan_fn_effects_expr(&f.node, scope, params, has_direct, callees);
                }
            }
            Expr::Lambda { body, .. } => match body {
                LambdaBody::Expr(e) => {
                    self.scan_fn_effects_expr(&e.node, scope, params, has_direct, callees);
                }
                LambdaBody::Block(stmts) => {
                    self.scan_fn_effects_stmts(stmts, scope, params, has_direct, callees);
                }
            },
            Expr::Realizes { proto, func } => {
                self.scan_fn_effects_expr(&proto.node, scope, params, has_direct, callees);
                self.scan_fn_effects_expr(&func.node, scope, params, has_direct, callees);
            }
            Expr::Indiff {
                construction,
                ideal,
                simulator,
            } => {
                self.scan_fn_effects_expr(&construction.node, scope, params, has_direct, callees);
                self.scan_fn_effects_expr(&ideal.node, scope, params, has_direct, callees);
                if let Some(sim) = simulator {
                    self.scan_fn_effects_expr(&sim.node, scope, params, has_direct, callees);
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

    fn mark_param_metadata(&self, p: &Param, env: &mut ScopeEnv) {
        if let Some(ty) = &p.ty {
            if is_group_type(ty, &self.declared_algebras) {
                env.group_owners.insert(p.name.clone());
            }
            if is_generator_type(ty) {
                env.group_generators.insert(p.name.clone());
            }
            if is_trusted_crypto_type(ty, &self.imported_std_names) {
                env.trusted_crypto_owners.insert(p.name.clone());
            }
        }
    }

    fn commit_consumed_masks(&mut self, env: &mut ScopeEnv) {
        for mask in std::mem::take(&mut self.stmt_consumed_masks) {
            env.fresh_masks.remove(&mask);
        }
    }

    fn push_finding(&mut self, finding: InfoFlowFinding) {
        let key = (
            finding.code.clone(),
            finding.protocol.clone(),
            finding.variable.clone(),
            finding.sink.clone(),
            finding.span.start,
            finding.span.end,
        );
        if self.seen_findings.insert(key) {
            self.findings.push(finding);
        }
    }

    fn is_declared_algebra(&self, name: &str) -> bool {
        if self.declared_algebras.contains(name) {
            return true;
        }
        for depth in (0..=self.module_stack.len()).rev() {
            let candidate = if depth == 0 {
                name.to_string()
            } else {
                format!("{}.{name}", self.module_stack[..depth].join("."))
            };
            if self.declared_algebras.contains(&candidate) {
                return true;
            }
        }
        false
    }

    fn is_group_owner_expr(&self, expr: &Expr, env: &ScopeEnv) -> bool {
        match expr {
            Expr::Ident(name) => {
                if env.group_owners.contains(name) {
                    return true;
                }
                if env.locally_bound.contains(name) {
                    return false;
                }
                self.is_declared_algebra(name)
                    || name.chars().next().is_some_and(|c| c.is_ascii_uppercase())
            }
            Expr::Field { base, field } => {
                let path = callee_path(expr);
                if self.is_declared_algebra(&path) {
                    return true;
                }
                let root = path.split('.').next().unwrap_or(&path);
                if env.locally_bound.contains(root) && !env.group_owners.contains(root) {
                    return false;
                }
                let _ = base;
                field.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                    || root == "std"
            }
            _ => false,
        }
    }

    fn is_verified_pow_generator(&self, expr: &Expr, env: &ScopeEnv) -> bool {
        match expr {
            Expr::Ident(name) => {
                if env.group_generators.contains(name) {
                    return true;
                }
                if env.locally_bound.contains(name) {
                    return false;
                }
                // Preserve legitimate DH `g^a` protocols where `g` is not locally
                // assigned a scalar or shadowed by a non-generator parameter.
                name == "g" || (name == "G" && self.is_declared_algebra(name))
            }
            Expr::Field { base, field } => {
                matches!(field.as_str(), "g" | "G" | "gen")
                    && self.is_group_owner_expr(&base.node, env)
            }
            _ => false,
        }
    }

    fn is_verified_mul_generator(&self, expr: &Expr, env: &ScopeEnv) -> bool {
        match expr {
            Expr::Ident(name) => {
                if env.group_generators.contains(name) {
                    return true;
                }
                if env.locally_bound.contains(name) {
                    return false;
                }
                // Only un-reassigned elliptic-curve generator `G` (never `base`/`gen`/`g`)
                // hides a scalar multiplier in additive EC notation `G * sk`.
                name == "G"
            }
            Expr::Field { base, field } => {
                matches!(field.as_str(), "g" | "G") && self.is_group_owner_expr(&base.node, env)
            }
            _ => false,
        }
    }

    fn extract_closure_binding(&mut self, expr: &Expr, env: &ScopeEnv) -> Option<usize> {
        match expr {
            Expr::Lambda { params, body } => {
                let id = self.closure_defs.len();
                self.closure_defs.push(ClosureDef {
                    params: params.clone(),
                    body: body.clone(),
                    captured_env: env.clone(),
                    module_scope: self.module_stack.clone(),
                });
                Some(id)
            }
            Expr::Ident(name) => env.closures.get(name).copied(),
            _ => None,
        }
    }

    fn is_trusted_crypto_init(&self, expr: &Expr, env: &ScopeEnv, scope: &[String]) -> bool {
        match expr {
            Expr::Ident(name) => {
                if env.trusted_crypto_owners.contains(name) {
                    return true;
                }
                if env.locally_bound.contains(name) {
                    return false;
                }
                self.imported_std_names.contains(name) || is_canonical_crypto_namespace(name)
            }
            Expr::Field { .. } => {
                let path = callee_path(expr);
                if path.is_empty() {
                    return false;
                }
                self.is_trusted_qualified_owner(&path, env)
            }
            Expr::Call { callee, .. } => {
                if self.is_shadowed_by_user_def(&callee.node, scope) {
                    return false;
                }
                match split_callee_owner_path(&callee.node) {
                    Some((Some(owner), _)) => self.is_trusted_qualified_owner(&owner, env),
                    Some((None, name)) => {
                        !env.locally_bound.contains(&name)
                            && (self.imported_std_names.contains(&name)
                                || is_canonical_crypto_namespace(&name))
                    }
                    None => false,
                }
            }
            _ => false,
        }
    }

    fn is_trusted_qualified_owner(&self, owner: &str, env: &ScopeEnv) -> bool {
        if owner == "std" || owner.starts_with("std.") {
            return true;
        }
        let root = owner.split('.').next().unwrap_or(owner);
        if env.locally_bound.contains(root) {
            return env.trusted_crypto_owners.contains(root);
        }
        self.imported_std_names.contains(owner)
            || self.imported_std_names.contains(root)
            || is_canonical_crypto_namespace(owner)
    }

    fn is_effective_hiding_callee(&self, callee: &Expr, env: &ScopeEnv, module_scope: &[String]) -> bool {
        if let Expr::Ident(name) = callee {
            if env.closures.contains_key(name) || env.locally_bound.contains(name) {
                return false;
            }
        }
        if self.is_shadowed_by_user_def(callee, module_scope) {
            return false;
        }
        if is_scheme_hiding_callee(callee, &self.schemes) {
            return true;
        }
        if let Some((Some(owner), _)) = split_callee_owner_path(callee) {
            if !self.is_trusted_qualified_owner(&owner, env) {
                return false;
            }
        }
        is_hiding_callee_name(callee, &self.schemes)
    }

    fn is_effective_xor_bytes_callee(&self, callee: &Expr, env: &ScopeEnv, module_scope: &[String]) -> bool {
        if let Expr::Ident(name) = callee {
            if env.closures.contains_key(name) || env.locally_bound.contains(name) {
                return false;
            }
        }
        if self.is_shadowed_by_user_def(callee, module_scope) {
            return false;
        }
        if let Some((Some(owner), _)) = split_callee_owner_path(callee) {
            if !self.is_trusted_qualified_owner(&owner, env) {
                return false;
            }
        }
        is_xor_bytes_callee(callee)
    }

    fn resolve_user_fn(&self, callee: &Expr, module_scope: &[String]) -> Option<String> {
        let path = callee_path(callee);
        if path.is_empty() {
            return None;
        }
        // 1. Check progressively outer enclosing module scopes (innermost first).
        for depth in (0..=module_scope.len()).rev() {
            let candidate = if depth == 0 {
                path.clone()
            } else {
                format!("{}.{path}", module_scope[..depth].join("."))
            };
            if self.user_fns.contains_key(&candidate) {
                return Some(candidate);
            }
        }
        // 2. Unambiguous suffix match across indexed user functions / scheme methods.
        let suffix = format!(".{path}");
        let mut matches = self
            .user_fns
            .keys()
            .filter(|q| q.ends_with(&suffix));
        let first = matches.next()?.clone();
        if matches.next().is_some() {
            return None;
        }
        Some(first)
    }

    fn is_shadowed_by_user_def(&self, callee: &Expr, module_scope: &[String]) -> bool {
        if self.resolve_user_fn(callee, module_scope).is_some() {
            return true;
        }
        let path = callee_path(callee);
        if path.is_empty() {
            return false;
        }
        // Check ambiguous user fn suffix match: still treat as shadowed so a user
        // definition blocks fallback to a builtin/symbolic hiding constructor.
        let suffix = format!(".{path}");
        if self.user_fns.keys().any(|q| q == &path || q.ends_with(&suffix)) {
            return true;
        }
        // Bare call shadowed by a user-defined `scheme` with the same name.
        if matches!(callee, Expr::Ident(_)) {
            for depth in (0..=module_scope.len()).rev() {
                let candidate = if depth == 0 {
                    path.clone()
                } else {
                    format!("{}.{path}", module_scope[..depth].join("."))
                };
                if self.user_schemes.contains(&candidate) {
                    return true;
                }
            }
            if self.user_scheme_short_names.contains(&path) {
                return true;
            }
        }
        false
    }

    fn visit_top_decls(&mut self, decls: &[Spanned<TopDecl>]) {
        self.emit_effects = true;
        self.compute_fn_effects();
        self.visit_top_decls_inner(decls);
    }

    fn visit_top_decls_inner(&mut self, decls: &[Spanned<TopDecl>]) {
        for item in decls {
            match &item.node {
                TopDecl::Module { name, body, .. }
                | TopDecl::Scheme { name, body, .. }
                | TopDecl::Algebra { name, body, .. } => {
                    self.module_stack.push(name.clone());
                    self.visit_top_decls_inner(body);
                    self.module_stack.pop();
                }
                TopDecl::Impl { path, body, .. } => {
                    let prev_len = self.module_stack.len();
                    self.module_stack.extend(path.iter().cloned());
                    self.visit_top_decls_inner(body);
                    self.module_stack.truncate(prev_len);
                }
                TopDecl::Protocol {
                    attrs,
                    name,
                    params,
                    body,
                    ..
                } => {
                    let mut env = ScopeEnv::default();
                    let param_names: BTreeSet<String> =
                        params.iter().map(|p| p.name.clone()).collect();
                    let scope = self.module_stack.clone();
                    let mut structural_secrets = BTreeSet::new();
                    self.collect_secret_params_in_proto(
                        body,
                        &param_names,
                        &scope,
                        &mut structural_secrets,
                    );
                    for p in params {
                        let is_secret = p.ty.as_ref().is_some_and(is_secret_type)
                            || has_secret_param_attr(attrs, &p.name)
                            || structural_secrets.contains(&p.name)
                            || is_secret_name(&p.name);
                        let val = if is_secret {
                            self.secret_vars.insert(p.name.clone());
                            FlowVal::secret(Some(p.name.clone()))
                        } else {
                            FlowVal::public()
                        };
                        env.set_overwrite(&p.name, val);
                        self.mark_param_metadata(p, &mut env);
                    }
                    let prev_proto = self.active_protocol.replace(name.clone());
                    let prev_consumed = std::mem::take(&mut self.stmt_consumed_masks);
                    self.visit_proto_stmts(name, body, &mut env, PcState::PUBLIC);
                    self.stmt_consumed_masks = prev_consumed;
                    self.active_protocol = prev_proto;
                }
                TopDecl::ZkTx {
                    name,
                    public_params,
                    private_params,
                    state,
                    requires,
                    ..
                } => {
                    let mut env = ScopeEnv::default();
                    for p in public_params {
                        env.set_overwrite(&p.name, FlowVal::public());
                        self.mark_param_metadata(p, &mut env);
                    }
                    for p in private_params {
                        env.set_overwrite(&p.name, FlowVal::secret(Some(p.name.clone())));
                        self.mark_param_metadata(p, &mut env);
                        self.secret_vars.insert(p.name.clone());
                    }
                    let prev_proto = self.active_protocol.replace(name.clone());
                    let prev_consumed = std::mem::take(&mut self.stmt_consumed_masks);
                    for (k, v) in state {
                        let val = self.eval_expr_val(&v.node, &env, PcState::PUBLIC);
                        self.commit_consumed_masks(&mut env);
                        if val.label() == Label::Secret {
                            self.secret_vars.insert(k.clone());
                        }
                        env.set_overwrite(k, val);
                        if is_zero_expr(&v.node) {
                            env.known_zero.insert(k.clone());
                        }
                    }
                    self.visit_stmts(name, None, requires, &mut env, PcState::PUBLIC);
                    self.stmt_consumed_masks = prev_consumed;
                    self.active_protocol = prev_proto;
                }
                TopDecl::Fn {
                    attrs,
                    name,
                    params,
                    body,
                    ..
                } => {
                    let mut env = ScopeEnv::default();
                    for p in params {
                        let is_secret = p.ty.as_ref().is_some_and(is_secret_type)
                            || has_secret_param_attr(attrs, &p.name)
                            || is_secret_name(&p.name);
                        let val = if is_secret {
                            self.secret_vars.insert(p.name.clone());
                            FlowVal::secret(Some(p.name.clone()))
                        } else {
                            FlowVal::public()
                        };
                        env.set_overwrite(&p.name, val);
                        self.mark_param_metadata(p, &mut env);
                    }
                    let prev_proto = self.active_protocol.replace(name.clone());
                    let prev_consumed = std::mem::take(&mut self.stmt_consumed_masks);
                    self.visit_stmts(name, None, body, &mut env, PcState::PUBLIC);
                    self.stmt_consumed_masks = prev_consumed;
                    self.active_protocol = prev_proto;
                }
                _ => {}
            }
        }
    }

    // -----------------------------------------------------------------------
    // Structural Secret Parameter Seeding (key / secret / exponent slots)
    // -----------------------------------------------------------------------

    fn collect_secret_params_in_proto(
        &self,
        stmts: &[Spanned<ProtoStmt>],
        params: &BTreeSet<String>,
        scope: &[String],
        out: &mut BTreeSet<String>,
    ) {
        if params.is_empty() {
            return;
        }
        for ps in stmts {
            match &ps.node {
                ProtoStmt::State(entries) => {
                    for (_, v) in entries {
                        self.collect_secret_params_in_expr(&v.node, params, scope, out);
                    }
                }
                ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                    self.collect_secret_params_in_proto(body, params, scope, out);
                }
                ProtoStmt::LoopRound { range, body, .. } => {
                    self.collect_secret_params_in_expr(&range.node, params, scope, out);
                    self.collect_secret_params_in_proto(body, params, scope, out);
                }
                ProtoStmt::PartyBlock { body, .. } => {
                    self.collect_secret_params_in_stmts(body, params, scope, out);
                }
                ProtoStmt::SendArrow { msg, .. } => {
                    self.collect_secret_params_in_expr(&msg.node, params, scope, out);
                }
                ProtoStmt::OnHandler {
                    args, guard, body, ..
                } => {
                    for a in args {
                        self.collect_secret_params_in_expr(&a.node, params, scope, out);
                    }
                    if let Some(g) = guard {
                        self.collect_secret_params_in_expr(&g.node, params, scope, out);
                    }
                    self.collect_secret_params_in_stmts(body, params, scope, out);
                }
                ProtoStmt::Stmt(s) => {
                    self.collect_secret_params_in_stmt(s, params, scope, out);
                }
            }
        }
    }

    fn collect_secret_params_in_stmts(
        &self,
        stmts: &[Spanned<Stmt>],
        params: &BTreeSet<String>,
        scope: &[String],
        out: &mut BTreeSet<String>,
    ) {
        for s in stmts {
            self.collect_secret_params_in_stmt(&s.node, params, scope, out);
        }
    }

    fn collect_secret_params_in_stmt(
        &self,
        stmt: &Stmt,
        params: &BTreeSet<String>,
        scope: &[String],
        out: &mut BTreeSet<String>,
    ) {
        match stmt {
            Stmt::Assign { value, .. }
            | Stmt::Sample { dist: value, .. }
            | Stmt::Recv { source: value, .. }
            | Stmt::Output(value)
            | Stmt::Yield(value)
            | Stmt::StepRound { round: value }
            | Stmt::Expr(value) => {
                self.collect_secret_params_in_expr(&value.node, params, scope, out);
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                self.collect_secret_params_in_expr(&cond.node, params, scope, out);
            }
            Stmt::Print(es) | Stmt::Log(es) => {
                for e in es {
                    self.collect_secret_params_in_expr(&e.node, params, scope, out);
                }
            }
            Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
                self.collect_secret_params_in_expr(&msg.node, params, scope, out);
            }
            Stmt::Leak(args) | Stmt::Plot { args } => {
                for a in args {
                    self.collect_secret_params_in_expr(&a.value.node, params, scope, out);
                }
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                self.collect_secret_params_in_expr(&e.node, params, scope, out);
            }
            Stmt::For { iter, body, .. } => {
                self.collect_secret_params_in_expr(&iter.node, params, scope, out);
                self.collect_secret_params_in_stmts(body, params, scope, out);
            }
            Stmt::While {
                cond,
                expected_iters,
                body,
            } => {
                self.collect_secret_params_in_expr(&cond.node, params, scope, out);
                if let Some(ei) = expected_iters {
                    self.collect_secret_params_in_expr(&ei.node, params, scope, out);
                }
                self.collect_secret_params_in_stmts(body, params, scope, out);
            }
            Stmt::Loop { body } => {
                self.collect_secret_params_in_stmts(body, params, scope, out);
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.collect_secret_params_in_expr(&cond.node, params, scope, out);
                self.collect_secret_params_in_stmts(then_branch, params, scope, out);
                if let Some(eb) = else_branch {
                    self.collect_secret_params_in_stmts(eb, params, scope, out);
                }
            }
            Stmt::Match { scrutinee, arms } => {
                self.collect_secret_params_in_expr(&scrutinee.node, params, scope, out);
                for (_, arm_body) in arms {
                    self.collect_secret_params_in_stmts(arm_body, params, scope, out);
                }
            }
            Stmt::Time { expr, iters, .. } => {
                self.collect_secret_params_in_expr(&expr.node, params, scope, out);
                if let Some(it) = iters {
                    self.collect_secret_params_in_expr(&it.node, params, scope, out);
                }
            }
            Stmt::BigO { target, vary } => {
                self.collect_secret_params_in_expr(&target.node, params, scope, out);
                for (_, v) in vary {
                    self.collect_secret_params_in_expr(&v.node, params, scope, out);
                }
            }
            Stmt::Return(None) | Stmt::Abort(_) | Stmt::Break(None) | Stmt::Continue => {}
        }
    }

    fn collect_secret_params_in_expr(
        &self,
        expr: &Expr,
        params: &BTreeSet<String>,
        scope: &[String],
        out: &mut BTreeSet<String>,
    ) {
        match expr {
            Expr::Binary { op, lhs, rhs } => {
                // Exponent of `g^x` (or general `base^x`) is a secret-slot usage.
                if *op == BinOp::Pow {
                    collect_param_idents(&rhs.node, params, out);
                }
                // Elliptic-curve scalar multiplication `G * x` / `x * G`.
                if *op == BinOp::Mul {
                    if is_mul_generator_expr(&lhs.node) {
                        collect_param_idents(&rhs.node, params, out);
                    } else if is_mul_generator_expr(&rhs.node) {
                        collect_param_idents(&lhs.node, params, out);
                    }
                }
                self.collect_secret_params_in_expr(&lhs.node, params, scope, out);
                self.collect_secret_params_in_expr(&rhs.node, params, scope, out);
            }
            Expr::Call { callee, args, .. } => {
                self.mark_call_secret_arg_params(&callee.node, args, params, scope, out);
                self.collect_secret_params_in_expr(&callee.node, params, scope, out);
                for a in args {
                    self.collect_secret_params_in_expr(&a.value.node, params, scope, out);
                }
            }
            Expr::Unary { expr: inner, .. }
            | Expr::Card(inner)
            | Expr::Prob(inner)
            | Expr::InlineSample(inner) => {
                self.collect_secret_params_in_expr(&inner.node, params, scope, out);
            }
            Expr::Field { base, .. } => {
                self.collect_secret_params_in_expr(&base.node, params, scope, out);
            }
            Expr::Index { base, index } => {
                self.collect_secret_params_in_expr(&base.node, params, scope, out);
                self.collect_secret_params_in_expr(&index.node, params, scope, out);
            }
            Expr::Slice { base, start, end } => {
                self.collect_secret_params_in_expr(&base.node, params, scope, out);
                if let Some(s) = start {
                    self.collect_secret_params_in_expr(&s.node, params, scope, out);
                }
                if let Some(e) = end {
                    self.collect_secret_params_in_expr(&e.node, params, scope, out);
                }
            }
            Expr::Range { start, end, .. } => {
                self.collect_secret_params_in_expr(&start.node, params, scope, out);
                self.collect_secret_params_in_expr(&end.node, params, scope, out);
            }
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
                for x in xs {
                    self.collect_secret_params_in_expr(&x.node, params, scope, out);
                }
            }
            Expr::Map(entries) => {
                for (k, v) in entries {
                    self.collect_secret_params_in_expr(&k.node, params, scope, out);
                    self.collect_secret_params_in_expr(&v.node, params, scope, out);
                }
            }
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                self.collect_secret_params_in_expr(&cond.node, params, scope, out);
                self.collect_secret_params_in_expr(&then_expr.node, params, scope, out);
                self.collect_secret_params_in_expr(&else_expr.node, params, scope, out);
            }
            Expr::ListComp {
                elem, iter, filter, ..
            }
            | Expr::SetComp {
                elem, iter, filter, ..
            } => {
                self.collect_secret_params_in_expr(&elem.node, params, scope, out);
                self.collect_secret_params_in_expr(&iter.node, params, scope, out);
                if let Some(f) = filter {
                    self.collect_secret_params_in_expr(&f.node, params, scope, out);
                }
            }
            Expr::Lambda { body, .. } => match body {
                LambdaBody::Expr(e) => {
                    self.collect_secret_params_in_expr(&e.node, params, scope, out);
                }
                LambdaBody::Block(stmts) => {
                    self.collect_secret_params_in_stmts(stmts, params, scope, out);
                }
            },
            Expr::Realizes { proto, func } => {
                self.collect_secret_params_in_expr(&proto.node, params, scope, out);
                self.collect_secret_params_in_expr(&func.node, params, scope, out);
            }
            Expr::Indiff {
                construction,
                ideal,
                simulator,
            } => {
                self.collect_secret_params_in_expr(&construction.node, params, scope, out);
                self.collect_secret_params_in_expr(&ideal.node, params, scope, out);
                if let Some(sim) = simulator {
                    self.collect_secret_params_in_expr(&sim.node, params, scope, out);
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

    fn mark_call_secret_arg_params(
        &self,
        callee: &Expr,
        args: &[CallArg],
        params: &BTreeSet<String>,
        scope: &[String],
        out: &mut BTreeSet<String>,
    ) {
        // Explicit named secret/key arguments always mark referenced parameters.
        for a in args {
            if let Some(name) = &a.name {
                if is_secret_kwarg_name(name) {
                    collect_param_idents(&a.value.node, params, out);
                }
            }
        }

        // Positional secret slots keyed on SchemeKind (even for spoofed schemes like
        // `FakeEnc is SymEnc`, whose arg 0 is still semantically declared as a key).
        if let Some((Some(owner), method)) = split_callee_owner_path(callee) {
            if let Some(meta) = lookup_scheme_meta_scoped(&self.schemes, &owner, scope) {
                let role = canonical_method_role(&method);
                let secret_idx = match (meta.kind, role) {
                    (SchemeKind::SymEnc | SchemeKind::BlockCipher, Some("encrypt" | "decrypt")) => {
                        Some(0)
                    }
                    (SchemeKind::PKE, Some("decrypt")) => Some(0),
                    (SchemeKind::KEM, Some("decapsulate")) => Some(0),
                    (SchemeKind::MAC, Some("tag" | "verify")) => Some(0),
                    (SchemeKind::Sig, Some("sign")) => Some(0),
                    _ => None,
                };
                if let Some(idx) = secret_idx {
                    if let Some(arg) = nth_positional_arg(args, idx) {
                        collect_param_idents(&arg.value.node, params, out);
                    }
                    return;
                }
                return;
            }
        }

        // Positional secret slots for canonical crypto primitives and symbolic constructors.
        let path = callee_path(callee);
        let lower_path = path.to_ascii_lowercase();
        let last = path.rsplit('.').next().unwrap_or(&path);
        let lower_last = last.to_ascii_lowercase();
        let owner_lower = split_callee_owner_path(callee)
            .and_then(|(owner, _)| owner)
            .map(|o| o.rsplit('.').next().unwrap_or(&o).to_ascii_lowercase())
            .unwrap_or_default();
        let role = canonical_method_role(last);
        let secret_idx = match lower_last.as_str() {
            "senc" | "sdec" | "adec" => Some(1),
            "pke_dec" => Some(0),
            _ if owner_lower == "symenc" && matches!(role, Some("encrypt" | "decrypt")) => Some(0),
            _ if owner_lower == "pke" && role == Some("decrypt") => Some(0),
            _ if owner_lower == "kem" && role == Some("decapsulate") => Some(0),
            _ if (owner_lower.starts_with("aes")
                || owner_lower.starts_with("chacha")
                || owner_lower.starts_with("aead")
                || owner_lower.starts_with("hmac")
                || owner_lower.starts_with("prf")
                || owner_lower.starts_with("mac")
                || owner_lower.starts_with("kdf"))
                && !matches!(role, Some("keygen" | "setup")) =>
            {
                Some(0)
            }
            _ if lower_last.starts_with("hmac")
                || lower_last.starts_with("prf")
                || lower_last.starts_with("mac")
                || lower_last.starts_with("aes")
                || lower_last.starts_with("chacha")
                || lower_last.starts_with("aead")
                || lower_last.starts_with("kdf")
                || lower_last.starts_with("decrypt")
                || lower_last.starts_with("dec_")
                || lower_path.ends_with(".symenc.encrypt") =>
            {
                Some(0)
            }
            _ => None,
        };
        if let Some(idx) = secret_idx {
            if let Some(arg) = nth_positional_arg(args, idx) {
                collect_param_idents(&arg.value.node, params, out);
            }
        }
    }

    // -----------------------------------------------------------------------
    // Protocol / Statement Traversal with Program-Counter (`pc`) Tracking
    // -----------------------------------------------------------------------

    fn visit_proto_stmts(
        &mut self,
        proto: &str,
        stmts: &[Spanned<ProtoStmt>],
        env: &mut ScopeEnv,
        pc: PcState<'_>,
    ) -> BlockOutcome {
        let mut cur_pc = OwnedPc::from_pc(pc);
        let mut term_pc: Option<OwnedPc> = None;
        for ps in stmts {
            match &ps.node {
                ProtoStmt::State(entries) => {
                    for (k, v) in entries {
                        let val = self.eval_expr_val(&v.node, env, cur_pc.as_ref());
                        self.commit_consumed_masks(env);
                        if val.label() == Label::Secret && self.emit_effects {
                            self.secret_vars.insert(k.clone());
                        }
                        let cid = self.extract_closure_binding(&v.node, env);
                        let scope = self.module_stack.clone();
                        let is_crypto = self.is_trusted_crypto_init(&v.node, env, &scope);
                        env.set_overwrite(k, val);
                        if is_zero_expr(&v.node) {
                            env.known_zero.insert(k.clone());
                        }
                        if let Some(id) = cid {
                            env.closures.insert(k.clone(), id);
                        }
                        if is_crypto {
                            env.trusted_crypto_owners.insert(k.clone());
                        }
                    }
                }
                ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                    let out = self.visit_proto_stmts(proto, body, env, cur_pc.as_ref());
                    if let Some(tpc) = out.term_pc {
                        cur_pc = join_owned_pc(&cur_pc, &tpc);
                        term_pc = Some(join_opt_pc(term_pc.as_ref(), &tpc));
                    }
                    if out.terminated {
                        return BlockOutcome {
                            terminated: true,
                            term_pc,
                        };
                    }
                }
                ProtoStmt::LoopRound { var, range, body } => {
                    let range_val = self.eval_expr_val(&range.node, env, cur_pc.as_ref());
                    self.commit_consumed_masks(env);
                    let loop_pc = join_pc(cur_pc.as_ref(), &range_val, &range.node, env);
                    let prev_val = env.labels.insert(
                        var.clone(),
                        FlowVal::public().apply_pc(loop_pc.label, loop_pc.origin.as_deref()),
                    );
                    let was_bound = env.locally_bound.insert(var.clone());
                    let out = self.visit_proto_stmts(proto, body, env, loop_pc.as_ref());
                    if let Some(old) = prev_val {
                        env.labels.insert(var.clone(), old);
                    } else {
                        env.labels.remove(var);
                    }
                    if !was_bound {
                        env.locally_bound.remove(var);
                    }
                    if let Some(tpc) = out.term_pc {
                        cur_pc = join_owned_pc(&cur_pc, &tpc);
                        term_pc = Some(join_opt_pc(term_pc.as_ref(), &tpc));
                    }
                }
                ProtoStmt::PartyBlock { party, body } => {
                    let out = self.visit_stmts(proto, Some(party.as_str()), body, env, cur_pc.as_ref());
                    if let Some(tpc) = out.term_pc {
                        cur_pc = join_owned_pc(&cur_pc, &tpc);
                        term_pc = Some(join_opt_pc(term_pc.as_ref(), &tpc));
                    }
                    if out.terminated {
                        return BlockOutcome {
                            terminated: true,
                            term_pc,
                        };
                    }
                }
                ProtoStmt::SendArrow { from, to, msg } => {
                    let sink = format!("{from} -> {to}");
                    let fallback = pick_span(msg.span, ps.span);
                    self.check_sink_spanned(proto, &sink, msg, fallback, env, cur_pc.as_ref());
                    self.commit_consumed_masks(env);
                }
                ProtoStmt::OnHandler { guard, body, .. } => {
                    let handler_pc = if let Some(g) = guard {
                        let g_val = self.eval_expr_val(&g.node, env, cur_pc.as_ref());
                        self.commit_consumed_masks(env);
                        join_pc(cur_pc.as_ref(), &g_val, &g.node, env)
                    } else {
                        OwnedPc::from_pc(cur_pc.as_ref())
                    };
                    let mut handler_env = env.clone();
                    let _ = self.visit_stmts(proto, None, body, &mut handler_env, handler_pc.as_ref());
                }
                ProtoStmt::Stmt(s) => {
                    let out = self.visit_stmt(proto, None, s, ps.span, env, cur_pc.as_ref());
                    if let Some(tpc) = out.term_pc {
                        cur_pc = join_owned_pc(&cur_pc, &tpc);
                        term_pc = Some(join_opt_pc(term_pc.as_ref(), &tpc));
                    }
                    if out.terminated {
                        return BlockOutcome {
                            terminated: true,
                            term_pc,
                        };
                    }
                }
            }
        }
        BlockOutcome {
            terminated: false,
            term_pc,
        }
    }

    fn visit_stmts(
        &mut self,
        proto: &str,
        party: Option<&str>,
        stmts: &[Spanned<Stmt>],
        env: &mut ScopeEnv,
        pc: PcState<'_>,
    ) -> BlockOutcome {
        let mut cur_pc = OwnedPc::from_pc(pc);
        let mut term_pc: Option<OwnedPc> = None;
        for s in stmts {
            let out = self.visit_stmt(proto, party, &s.node, s.span, env, cur_pc.as_ref());
            if let Some(tpc) = out.term_pc {
                cur_pc = join_owned_pc(&cur_pc, &tpc);
                term_pc = Some(join_opt_pc(term_pc.as_ref(), &tpc));
            }
            if out.terminated {
                return BlockOutcome {
                    terminated: true,
                    term_pc,
                };
            }
        }
        BlockOutcome {
            terminated: false,
            term_pc,
        }
    }

    fn visit_stmt(
        &mut self,
        proto: &str,
        party: Option<&str>,
        stmt: &Stmt,
        stmt_span: Span,
        env: &mut ScopeEnv,
        pc: PcState<'_>,
    ) -> BlockOutcome {
        match stmt {
            Stmt::Assign {
                pattern,
                ty,
                value,
            } => {
                let mut val = self.eval_expr_val(&value.node, env, pc);
                self.commit_consumed_masks(env);
                if ty.as_ref().is_some_and(is_secret_type) && val.label() != Label::Declassified {
                    let orig = val.secret_origin().map(str::to_string).or_else(|| {
                        let mut ids = Vec::new();
                        collect_pattern_idents(pattern, &mut ids);
                        ids.into_iter().next()
                    });
                    val = FlowVal::secret(orig);
                }
                if val.label() == Label::Declassified && self.emit_effects {
                    for id in collect_declassified_idents(&value.node) {
                        self.declassified_vars.insert(id);
                    }
                }
                let is_zero = is_zero_expr_in_env(&value.node, env);
                let cid = self.extract_closure_binding(&value.node, env);
                let scope = self.module_stack.clone();
                let is_crypto = self.is_trusted_crypto_init(&value.node, env, &scope);
                self.bind_pattern_val(pattern, &val, env, true);
                if let Pattern::Ident(name) = pattern {
                    if is_zero {
                        env.known_zero.insert(name.clone());
                    }
                    if let Some(id) = cid {
                        env.closures.insert(name.clone(), id);
                    }
                    if is_crypto {
                        env.trusted_crypto_owners.insert(name.clone());
                    }
                }
                BlockOutcome::normal()
            }
            Stmt::Sample { pattern, dist } => {
                let is_hiding = self.is_sample_hiding_call(&dist.node, env);
                self.commit_consumed_masks(env);
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for var in bound {
                    let is_pub_coin = is_public_coin_challenge(party, &var);
                    let val = if is_hiding {
                        // Calls like `(C_r, wit) <-$ enc.encrypt_batch(...)` produce public
                        // ciphertexts/proofs alongside optional secret witness components.
                        if is_secret_name(&var) {
                            FlowVal::secret(Some(var.clone()))
                        } else {
                            FlowVal::public()
                        }
                    } else if is_pub_coin {
                        // Verifier public-coin challenge (e.g. `V: c <-$ Z_q` in Sigma protocols).
                        FlowVal::public()
                    } else {
                        // Direct random sampling (`r <-$ Z_q`, `k <-$ uniform(...)`) creates
                        // a fresh secret coin / one-time pad mask.
                        FlowVal::secret(Some(var.clone()))
                    };
                    let final_val = val.apply_pc(pc.label, pc.origin);
                    if final_val.label() == Label::Secret && self.emit_effects {
                        self.secret_vars.insert(var.clone());
                    }
                    env.set_overwrite(&var, final_val);
                    if !is_hiding && !is_pub_coin && !pc.is_secret() {
                        env.fresh_masks.insert(var);
                    }
                }
                BlockOutcome::normal()
            }
            Stmt::Recv { pattern, .. } => {
                let val = FlowVal::public().apply_pc(pc.label, pc.origin);
                self.bind_pattern_val(pattern, &val, env, true);
                BlockOutcome::normal()
            }
            Stmt::Send { msg, to } => {
                let sink = format!("send({to})");
                let fallback = pick_span(msg.span, stmt_span);
                self.check_sink_spanned(proto, &sink, msg, fallback, env, pc);
                self.commit_consumed_masks(env);
                BlockOutcome::normal()
            }
            Stmt::Output(expr) => {
                let fallback = pick_span(expr.span, stmt_span);
                self.check_sink_spanned(proto, "output", expr, fallback, env, pc);
                self.commit_consumed_masks(env);
                BlockOutcome::normal()
            }
            Stmt::Leak(args) => {
                for arg in args {
                    let fallback = pick_span(arg.value.span, stmt_span);
                    self.check_sink_spanned(proto, "leak", &arg.value, fallback, env, pc);
                }
                self.commit_consumed_masks(env);
                BlockOutcome::normal()
            }
            Stmt::Return(opt_expr) => {
                if let Some(expr) = opt_expr {
                    let val = self.eval_expr_val(&expr.node, env, pc);
                    self.commit_consumed_masks(env);
                    self.record_return(val);
                }
                BlockOutcome {
                    terminated: true,
                    term_pc: if pc.is_secret() {
                        Some(OwnedPc::from_pc(pc))
                    } else {
                        None
                    },
                }
            }
            Stmt::Abort(_) | Stmt::Break(_) | Stmt::Continue => {
                if let Stmt::Break(Some(expr)) = stmt {
                    let _ = self.eval_expr_val(&expr.node, env, pc);
                    self.commit_consumed_masks(env);
                }
                BlockOutcome {
                    terminated: true,
                    term_pc: if pc.is_secret() {
                        Some(OwnedPc::from_pc(pc))
                    } else {
                        None
                    },
                }
            }
            Stmt::For { var, iter, body } => {
                let iter_val = self.eval_expr_val(&iter.node, env, pc);
                self.commit_consumed_masks(env);
                let loop_pc = join_pc(pc, &iter_val, &iter.node, env);
                let elem_val = iter_val
                    .as_scalar()
                    .apply_pc(loop_pc.label, loop_pc.origin.as_deref());
                // Bounded fixed-point iteration so loop-carried taint converges before
                // emitting sink diagnostics once.
                let prev_emit = self.emit_effects;
                self.emit_effects = false;
                let mut iter_env = env.clone();
                let mut loop_term_pc: Option<OwnedPc> = None;
                for _ in 0..MAX_LOOP_FIXPOINT_ITERS {
                    let before = iter_env.clone();
                    let mut body_env = iter_env.clone();
                    self.bind_pattern_val(var, &elem_val, &mut body_env, true);
                    let out = self.visit_stmts(proto, party, body, &mut body_env, loop_pc.as_ref());
                    if let Some(tpc) = out.term_pc {
                        loop_term_pc = Some(join_opt_pc(loop_term_pc.as_ref(), &tpc));
                    }
                    merge_env(&mut iter_env, &body_env);
                    if iter_env == before {
                        break;
                    }
                }
                self.emit_effects = prev_emit;
                if self.emit_effects {
                    let mut final_env = iter_env.clone();
                    self.bind_pattern_val(var, &elem_val, &mut final_env, true);
                    let out = self.visit_stmts(proto, party, body, &mut final_env, loop_pc.as_ref());
                    if let Some(tpc) = out.term_pc {
                        loop_term_pc = Some(join_opt_pc(loop_term_pc.as_ref(), &tpc));
                    }
                    merge_env(&mut iter_env, &final_env);
                }
                merge_env(env, &iter_env);
                BlockOutcome {
                    terminated: false,
                    term_pc: loop_term_pc,
                }
            }
            Stmt::While { cond, body, .. } => {
                let prev_emit = self.emit_effects;
                self.emit_effects = false;
                let mut iter_env = env.clone();
                let mut loop_pc = OwnedPc::from_pc(pc);
                let mut loop_term_pc: Option<OwnedPc> = None;
                for _ in 0..MAX_LOOP_FIXPOINT_ITERS {
                    let before = iter_env.clone();
                    let cond_val = self.eval_expr_val(&cond.node, &iter_env, pc);
                    self.commit_consumed_masks(&mut iter_env);
                    let next_pc = join_pc(loop_pc.as_ref(), &cond_val, &cond.node, &iter_env);
                    let pc_changed = next_pc.label != loop_pc.label;
                    loop_pc = next_pc;
                    let mut body_env = iter_env.clone();
                    let out = self.visit_stmts(proto, party, body, &mut body_env, loop_pc.as_ref());
                    if let Some(tpc) = out.term_pc {
                        loop_term_pc = Some(join_opt_pc(loop_term_pc.as_ref(), &tpc));
                    }
                    merge_env(&mut iter_env, &body_env);
                    if iter_env == before && !pc_changed {
                        break;
                    }
                }
                self.emit_effects = prev_emit;
                if self.emit_effects {
                    let cond_val = self.eval_expr_val(&cond.node, &iter_env, pc);
                    self.commit_consumed_masks(&mut iter_env);
                    loop_pc = join_pc(loop_pc.as_ref(), &cond_val, &cond.node, &iter_env);
                    let mut final_env = iter_env.clone();
                    let out = self.visit_stmts(proto, party, body, &mut final_env, loop_pc.as_ref());
                    if let Some(tpc) = out.term_pc {
                        loop_term_pc = Some(join_opt_pc(loop_term_pc.as_ref(), &tpc));
                    }
                    merge_env(&mut iter_env, &final_env);
                }
                merge_env(env, &iter_env);
                BlockOutcome {
                    terminated: false,
                    term_pc: loop_term_pc,
                }
            }
            Stmt::Loop { body } => {
                let prev_emit = self.emit_effects;
                self.emit_effects = false;
                let mut iter_env = env.clone();
                let mut loop_term_pc: Option<OwnedPc> = None;
                for _ in 0..MAX_LOOP_FIXPOINT_ITERS {
                    let before = iter_env.clone();
                    let mut body_env = iter_env.clone();
                    let out = self.visit_stmts(proto, party, body, &mut body_env, pc);
                    if let Some(tpc) = out.term_pc {
                        loop_term_pc = Some(join_opt_pc(loop_term_pc.as_ref(), &tpc));
                    }
                    merge_env(&mut iter_env, &body_env);
                    if iter_env == before {
                        break;
                    }
                }
                self.emit_effects = prev_emit;
                if self.emit_effects {
                    let mut final_env = iter_env.clone();
                    let out = self.visit_stmts(proto, party, body, &mut final_env, pc);
                    if let Some(tpc) = out.term_pc {
                        loop_term_pc = Some(join_opt_pc(loop_term_pc.as_ref(), &tpc));
                    }
                    merge_env(&mut iter_env, &final_env);
                }
                merge_env(env, &iter_env);
                BlockOutcome {
                    terminated: false,
                    term_pc: loop_term_pc,
                }
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let cond_val = self.eval_expr_val(&cond.node, env, pc);
                self.commit_consumed_masks(env);
                let branch_pc = join_pc(pc, &cond_val, &cond.node, env);
                let mut then_env = env.clone();
                let then_out =
                    self.visit_stmts(proto, party, then_branch, &mut then_env, branch_pc.as_ref());
                let (else_out, else_env_opt) = if let Some(eb) = else_branch {
                    let mut else_env = env.clone();
                    let out = self.visit_stmts(proto, party, eb, &mut else_env, branch_pc.as_ref());
                    (out, Some(else_env))
                } else {
                    (BlockOutcome::normal(), None)
                };

                let mut out_term_pc: Option<OwnedPc> = None;
                if let Some(tpc) = then_out.term_pc {
                    out_term_pc = Some(join_opt_pc(out_term_pc.as_ref(), &tpc));
                }
                if let Some(tpc) = else_out.term_pc {
                    out_term_pc = Some(join_opt_pc(out_term_pc.as_ref(), &tpc));
                }

                if then_out.terminated && else_out.terminated {
                    if branch_pc.is_secret() {
                        out_term_pc = Some(join_opt_pc(out_term_pc.as_ref(), &branch_pc));
                    }
                    return BlockOutcome {
                        terminated: true,
                        term_pc: out_term_pc,
                    };
                }
                if then_out.terminated || else_out.terminated {
                    if branch_pc.is_secret() {
                        out_term_pc = Some(join_opt_pc(out_term_pc.as_ref(), &branch_pc));
                    }
                    if !then_out.terminated {
                        merge_env(env, &then_env);
                    }
                    if !else_out.terminated {
                        if let Some(else_env) = &else_env_opt {
                            merge_env(env, else_env);
                        }
                    }
                } else {
                    merge_env(env, &then_env);
                    if let Some(else_env) = &else_env_opt {
                        merge_env(env, else_env);
                    }
                }
                BlockOutcome {
                    terminated: false,
                    term_pc: out_term_pc,
                }
            }
            Stmt::Match { scrutinee, arms } => {
                let scrut_val = self.eval_expr_val(&scrutinee.node, env, pc);
                self.commit_consumed_masks(env);
                let arm_pc = join_pc(pc, &scrut_val, &scrutinee.node, env);
                let pat_val = scrut_val
                    .as_scalar()
                    .apply_pc(arm_pc.label, arm_pc.origin.as_deref());
                let base = env.clone();
                let mut any_terminated = false;
                let mut all_terminated = !arms.is_empty();
                let mut out_term_pc: Option<OwnedPc> = None;
                for (pat, arm_body) in arms {
                    let mut arm_env = base.clone();
                    self.bind_pattern_val(pat, &pat_val, &mut arm_env, true);
                    let out =
                        self.visit_stmts(proto, party, arm_body, &mut arm_env, arm_pc.as_ref());
                    if let Some(tpc) = out.term_pc {
                        out_term_pc = Some(join_opt_pc(out_term_pc.as_ref(), &tpc));
                    }
                    if out.terminated {
                        any_terminated = true;
                    } else {
                        all_terminated = false;
                        merge_env(env, &arm_env);
                    }
                }
                if any_terminated && arm_pc.is_secret() {
                    out_term_pc = Some(join_opt_pc(out_term_pc.as_ref(), &arm_pc));
                }
                let exhaustive = arms
                    .iter()
                    .any(|(pat, _)| matches!(pat, Pattern::Wildcard | Pattern::Ident(_)));
                BlockOutcome {
                    terminated: all_terminated && exhaustive,
                    term_pc: out_term_pc,
                }
            }
            Stmt::Expr(e) => {
                if !pc.is_secret() && is_declassify_call(&e.node) && self.emit_effects {
                    for id in collect_declassified_idents(&e.node) {
                        self.declassified_vars.insert(id.clone());
                        env.set_overwrite(id, FlowVal::declassified(None));
                    }
                } else {
                    // Execute bare call expressions (e.g. `helper_sink(secret)`) so
                    // callee sink effects are emitted context-sensitively.
                    let _ = self.eval_expr_val(&e.node, env, pc);
                    self.commit_consumed_masks(env);
                }
                BlockOutcome::normal()
            }
            _ => BlockOutcome::normal(),
        }
    }

    fn bind_pattern_val(
        &mut self,
        pat: &Pattern,
        val: &FlowVal,
        env: &mut ScopeEnv,
        overwrite: bool,
    ) {
        match pat {
            Pattern::Ident(var) => {
                let scalar = val.as_scalar();
                if scalar.label() == Label::Declassified && self.emit_effects {
                    self.declassified_vars.insert(var.clone());
                } else if scalar.label() == Label::Secret && self.emit_effects {
                    self.secret_vars.insert(var.clone());
                }
                if overwrite {
                    env.set_overwrite(var.clone(), scalar);
                } else {
                    let merged = match env.get(var) {
                        Some(existing) => FlowVal::join(existing, &scalar),
                        None => scalar,
                    };
                    env.fresh_masks.remove(var);
                    env.set(var.clone(), merged);
                }
            }
            Pattern::Tuple(ps) => {
                if let FlowVal::Tuple(vs) = val {
                    if ps.len() == vs.len() {
                        for (p, v) in ps.iter().zip(vs.iter()) {
                            self.bind_pattern_val(p, v, env, overwrite);
                        }
                        return;
                    }
                }
                let scalar = val.as_scalar();
                for p in ps {
                    self.bind_pattern_val(p, &scalar, env, overwrite);
                }
            }
            Pattern::Constructor { args, .. } => {
                let scalar = val.as_scalar();
                for p in args {
                    self.bind_pattern_val(p, &scalar, env, overwrite);
                }
            }
            Pattern::Index { base, index } => {
                let idx_val = self.eval_expr_val(&index.node, env, PcState::PUBLIC);
                let joined = FlowVal::join(&val.as_scalar(), &idx_val.as_scalar());
                let merged = match env.get(base) {
                    Some(existing) => FlowVal::join(existing, &joined),
                    None => joined,
                };
                if merged.label() == Label::Secret && self.emit_effects {
                    self.secret_vars.insert(base.clone());
                }
                env.fresh_masks.remove(base);
                env.set(base.clone(), merged);
            }
            Pattern::Field { base, .. } => {
                let scalar = val.as_scalar();
                let merged = match env.get(base) {
                    Some(existing) => FlowVal::join(existing, &scalar),
                    None => scalar,
                };
                if merged.label() == Label::Secret && self.emit_effects {
                    self.secret_vars.insert(base.clone());
                }
                env.fresh_masks.remove(base);
                env.set(base.clone(), merged);
            }
            Pattern::Wildcard | Pattern::Literal(_) => {}
        }
    }

    fn record_return(&mut self, val: FlowVal) {
        self.return_acc = Some(match self.return_acc.take() {
            Some(prev) => FlowVal::join(&prev, &val),
            None => val,
        });
    }

    fn check_sink_spanned(
        &mut self,
        proto: &str,
        sink: &str,
        expr: &Spanned<Expr>,
        fallback_span: Span,
        env: &ScopeEnv,
        pc: PcState<'_>,
    ) {
        let span = pick_span(expr.span, fallback_span);
        match &expr.node {
            Expr::Tuple(elems) | Expr::List(elems) | Expr::Set(elems) => {
                for e in elems {
                    self.check_sink_spanned(proto, sink, e, span, env, pc);
                }
            }
            Expr::Map(entries) => {
                for (k, v) in entries {
                    self.check_sink_spanned(proto, sink, k, span, env, pc);
                    self.check_sink_spanned(proto, sink, v, span, env, pc);
                }
            }
            _ => {
                if !self.emit_effects {
                    return;
                }
                let val = self.eval_expr_val(&expr.node, env, pc);
                if val.label() == Label::Declassified {
                    for id in collect_declassified_idents(&expr.node) {
                        self.declassified_vars.insert(id);
                    }
                    return;
                }
                if val.label() == Label::Secret {
                    let direct_var = primary_secret_var(&expr.node, env);
                    let origin = val.secret_origin().map(str::to_string);
                    let var = direct_var
                        .clone()
                        .or_else(|| origin.clone())
                        .unwrap_or_else(|| expr_short_name(&expr.node));
                    self.findings_push_leak(proto, sink, var, origin, span);
                }
            }
        }
    }

    fn findings_push_leak(
        &mut self,
        proto: &str,
        sink: &str,
        var: String,
        origin: Option<String>,
        span: Span,
    ) {
        self.secret_vars.insert(var.clone());
        let message = match &origin {
            Some(orig) if orig != &var => format!(
                "secret-tainted variable `{var}` (influenced by `{orig}`) flows into `{sink}` in protocol `{proto}` without cryptographic hiding or explicit `declassify(...)`"
            ),
            _ => format!(
                "secret variable `{var}` flows directly into `{sink}` in protocol `{proto}` without cryptographic hiding or explicit `declassify(...)`"
            ),
        };
        self.push_finding(InfoFlowFinding {
            code: "E_INFOFLOW_SECRET_LEAK".to_string(),
            protocol: proto.to_string(),
            variable: var.clone(),
            sink: sink.to_string(),
            message,
            repair_hint: format!(
                "Hide `{var}` via encryption, commitment, hash, group exponentiation (e.g. `g^{var}`), one-time pad masking, or wrap in `declassify({var})` if intentional."
            ),
            span,
        });
    }

    // -----------------------------------------------------------------------
    // Expression Evaluation & Interprocedural User `fn` / `scheme` Summaries
    // -----------------------------------------------------------------------

    fn is_sample_hiding_call(&mut self, expr: &Expr, env: &ScopeEnv) -> bool {
        let Expr::Call { callee, args, .. } = expr else {
            return false;
        };
        let scope = self.module_stack.clone();
        if let Expr::Lambda { params, body } = &callee.node {
            let def = ClosureDef {
                params: params.clone(),
                body: body.clone(),
                captured_env: env.clone(),
                module_scope: scope,
            };
            let val = self.eval_closure_def(None, def, args, env, PcState::PUBLIC);
            return val.label() == Label::Public;
        }
        if let Expr::Ident(name) = &callee.node {
            if let Some(&cid) = env.closures.get(name) {
                let val = self.eval_closure_call(cid, args, env, PcState::PUBLIC);
                return val.label() == Label::Public;
            }
            if env.locally_bound.contains(name) {
                return false;
            }
        }
        if let Some(fn_key) = self.resolve_user_fn(&callee.node, &scope) {
            let val = self.eval_user_fn_call(&fn_key, args, env, PcState::PUBLIC);
            return val.label() == Label::Public;
        }
        self.is_effective_hiding_callee(&callee.node, env, &scope)
    }

    fn eval_closure_call(
        &mut self,
        closure_id: usize,
        args: &[CallArg],
        caller_env: &ScopeEnv,
        pc: PcState<'_>,
    ) -> FlowVal {
        let Some(def) = self.closure_defs.get(closure_id).cloned() else {
            let mut acc = FlowVal::public();
            for a in args {
                acc = FlowVal::join(&acc, &self.eval_expr_val(&a.value.node, caller_env, pc));
            }
            return acc.apply_pc(pc.label, pc.origin);
        };
        self.eval_closure_def(Some(closure_id), def, args, caller_env, pc)
    }

    fn eval_closure_def(
        &mut self,
        closure_id: Option<usize>,
        def: ClosureDef,
        args: &[CallArg],
        caller_env: &ScopeEnv,
        pc: PcState<'_>,
    ) -> FlowVal {
        let arg_vals: Vec<(Option<String>, FlowVal, Option<usize>, bool)> = args
            .iter()
            .map(|a| {
                (
                    a.name.clone(),
                    self.eval_expr_val(&a.value.node, caller_env, PcState::PUBLIC),
                    self.extract_closure_binding(&a.value.node, caller_env),
                    is_zero_expr_in_env(&a.value.node, caller_env),
                )
            })
            .collect();

        let is_cycle = closure_id.is_some_and(|cid| self.closure_call_stack.contains(&cid));
        if is_cycle
            || self.call_stack.len() + self.closure_call_stack.len() >= MAX_SUMMARY_CALL_DEPTH
        {
            self.hit_cycle_or_limit = true;
            let mut acc = FlowVal::public();
            for (_, v, _, _) in &arg_vals {
                acc = FlowVal::join(&acc, v);
            }
            for v in def.captured_env.labels.values() {
                if v.label() == Label::Secret {
                    acc = FlowVal::join(&acc, v);
                }
            }
            return acc.apply_pc(pc.label, pc.origin);
        }

        let mut callee_env = def.captured_env;
        let mut used_arg = vec![false; arg_vals.len()];
        let mut assigned_param: Vec<Option<(FlowVal, Option<usize>, bool)>> =
            vec![None; def.params.len()];
        for (idx, p) in def.params.iter().enumerate() {
            if let Some((ai, (_, v, cid, is_zero))) = arg_vals
                .iter()
                .enumerate()
                .find(|(ai, (name, _, _, _))| {
                    !used_arg[*ai] && name.as_deref() == Some(p.name.as_str())
                })
            {
                used_arg[ai] = true;
                assigned_param[idx] = Some((v.clone(), *cid, *is_zero));
            }
        }
        let pos_indices: Vec<usize> = arg_vals
            .iter()
            .enumerate()
            .filter(|(ai, (name, _, _, _))| !used_arg[*ai] && name.is_none())
            .map(|(ai, _)| ai)
            .collect();
        let mut pos_iter = pos_indices.into_iter();
        for slot in &mut assigned_param {
            if slot.is_none() {
                if let Some(ai) = pos_iter.next() {
                    used_arg[ai] = true;
                    *slot = Some((arg_vals[ai].1.clone(), arg_vals[ai].2, arg_vals[ai].3));
                }
            }
        }
        for (p, slot) in def.params.iter().zip(assigned_param.into_iter()) {
            let (bound, cid, is_zero) = slot.unwrap_or_else(|| {
                let v = if p.ty.as_ref().is_some_and(is_secret_type) || is_secret_name(&p.name) {
                    FlowVal::secret(Some(p.name.clone()))
                } else {
                    FlowVal::public()
                };
                (v, None, false)
            });
            callee_env.set_overwrite(&p.name, bound);
            self.mark_param_metadata(p, &mut callee_env);
            if is_zero {
                callee_env.known_zero.insert(p.name.clone());
            }
            if let Some(id) = cid {
                callee_env.closures.insert(p.name.clone(), id);
            }
        }
        let mut extra_taint = FlowVal::public();
        for (ai, (_, v, _, _)) in arg_vals.iter().enumerate() {
            if !used_arg[ai] {
                extra_taint = FlowVal::join(&extra_taint, v);
            }
        }

        let prev_module = std::mem::replace(&mut self.module_stack, def.module_scope);
        let prev_ret = self.return_acc.take();
        let prev_consumed = std::mem::take(&mut self.stmt_consumed_masks);
        if let Some(cid) = closure_id {
            self.closure_call_stack.push(cid);
        }
        let proto_name = self
            .active_protocol
            .clone()
            .unwrap_or_else(|| "<lambda>".to_string());

        let raw_ret = match def.body {
            LambdaBody::Expr(e) => self.eval_expr_val(&e.node, &callee_env, pc),
            LambdaBody::Block(stmts) => {
                self.visit_stmts(&proto_name, None, &stmts, &mut callee_env, pc);
                let prev_emit = self.emit_effects;
                self.emit_effects = false;
                self.eval_tail_stmt_return(&stmts, &callee_env, pc);
                self.emit_effects = prev_emit;
                self.return_acc.take().unwrap_or_else(FlowVal::public)
            }
        };

        if closure_id.is_some() {
            self.closure_call_stack.pop();
        }
        self.return_acc = prev_ret;
        self.stmt_consumed_masks = prev_consumed;
        self.module_stack = prev_module;

        let combined = if extra_taint.label() == Label::Secret {
            FlowVal::join(&raw_ret, &extra_taint)
        } else {
            raw_ret
        };
        combined.apply_pc(pc.label, pc.origin)
    }

    fn eval_user_fn_call(
        &mut self,
        fn_key: &str,
        args: &[CallArg],
        caller_env: &ScopeEnv,
        pc: PcState<'_>,
    ) -> FlowVal {
        let arg_vals: Vec<(Option<String>, FlowVal, Option<usize>, bool)> = args
            .iter()
            .map(|a| {
                (
                    a.name.clone(),
                    self.eval_expr_val(&a.value.node, caller_env, PcState::PUBLIC),
                    self.extract_closure_binding(&a.value.node, caller_env),
                    is_zero_expr_in_env(&a.value.node, caller_env),
                )
            })
            .collect();

        // Cycle or recursion-depth overflow: conservatively propagate all argument taint.
        if self.call_stack.iter().any(|k| k == fn_key)
            || self.call_stack.len() + self.closure_call_stack.len() >= MAX_SUMMARY_CALL_DEPTH
        {
            self.hit_cycle_or_limit = true;
            let mut acc = FlowVal::public();
            for (_, v, _, _) in &arg_vals {
                acc = FlowVal::join(&acc, v);
            }
            return acc.apply_pc(pc.label, pc.origin);
        }

        let Some(def) = self.user_fns.get(fn_key).cloned() else {
            let mut acc = FlowVal::public();
            for (_, v, _, _) in &arg_vals {
                acc = FlowVal::join(&acc, v);
            }
            return acc.apply_pc(pc.label, pc.origin);
        };

        // Match named and positional arguments to callee parameters.
        let mut callee_env = ScopeEnv::default();
        let mut used_arg = vec![false; arg_vals.len()];
        let mut arg_cache_keys = Vec::with_capacity(def.params.len());
        let mut fallback_secret_origin: Option<String> = None;
        let mut has_closure_arg = false;

        // First pass: named args.
        let mut assigned_param: Vec<Option<(FlowVal, Option<usize>, bool)>> =
            vec![None; def.params.len()];
        for (idx, p) in def.params.iter().enumerate() {
            if let Some((ai, (_, v, cid, is_zero))) = arg_vals
                .iter()
                .enumerate()
                .find(|(ai, (name, _, _, _))| {
                    !used_arg[*ai] && name.as_deref() == Some(p.name.as_str())
                })
            {
                used_arg[ai] = true;
                assigned_param[idx] = Some((v.clone(), *cid, *is_zero));
            }
        }
        // Second pass: positional args.
        let pos_indices: Vec<usize> = arg_vals
            .iter()
            .enumerate()
            .filter(|(ai, (name, _, _, _))| !used_arg[*ai] && name.is_none())
            .map(|(ai, _)| ai)
            .collect();
        let mut pos_iter = pos_indices.into_iter();
        for slot in &mut assigned_param {
            if slot.is_none() {
                if let Some(ai) = pos_iter.next() {
                    used_arg[ai] = true;
                    *slot = Some((arg_vals[ai].1.clone(), arg_vals[ai].2, arg_vals[ai].3));
                }
            }
        }

        for (p, slot) in def.params.iter().zip(assigned_param.into_iter()) {
            let (bound, cid, is_zero) = slot.unwrap_or_else(|| {
                let v = if p.ty.as_ref().is_some_and(is_secret_type) || is_secret_name(&p.name) {
                    FlowVal::secret(Some(p.name.clone()))
                } else {
                    FlowVal::public()
                };
                (v, None, false)
            });
            if cid.is_some() {
                has_closure_arg = true;
            }
            if fallback_secret_origin.is_none() {
                if let Some(orig) = bound.secret_origin() {
                    fallback_secret_origin = Some(orig.to_string());
                }
            }
            arg_cache_keys.push((bound.cache_key(), is_zero));
            callee_env.set_overwrite(&p.name, bound);
            self.mark_param_metadata(p, &mut callee_env);
            if is_zero {
                callee_env.known_zero.insert(p.name.clone());
            }
            if let Some(id) = cid {
                callee_env.closures.insert(p.name.clone(), id);
            }
        }

        // Check if any extra unmatched arguments carry secrets.
        let mut extra_taint = FlowVal::public();
        for (ai, (_, v, _, _)) in arg_vals.iter().enumerate() {
            if !used_arg[ai] {
                extra_taint = FlowVal::join(&extra_taint, v);
            }
        }

        // Cache keyed on `(fn_key, arg_label_shapes)`. Context-sensitive on tuple
        // element labels and known-zero flags while staying O(1) across repeated pure call sites.
        // Bypass cache when effect emission is active for a sink-bearing function or
        // when any closure argument is passed.
        let must_execute_effects = self.emit_effects && self.fn_has_effects.contains(fn_key);
        let cache_key = (fn_key.to_string(), arg_cache_keys);
        let raw_ret = if !must_execute_effects && !has_closure_arg {
            if let Some(cached) = self.summary_cache.get(&cache_key) {
                retarget_secret_origin(cached, fallback_secret_origin.as_deref())
            } else {
                self.execute_user_fn_body(fn_key, def, &mut callee_env, pc, cache_key, has_closure_arg)
            }
        } else {
            self.execute_user_fn_body(fn_key, def, &mut callee_env, pc, cache_key, has_closure_arg)
        };

        let combined = if extra_taint.label() == Label::Secret {
            FlowVal::join(&raw_ret, &extra_taint)
        } else {
            raw_ret
        };
        combined.apply_pc(pc.label, pc.origin)
    }

    fn execute_user_fn_body(
        &mut self,
        fn_key: &str,
        def: UserFnDef,
        callee_env: &mut ScopeEnv,
        pc: PcState<'_>,
        cache_key: (String, Vec<(LabelKey, bool)>),
        has_closure_arg: bool,
    ) -> FlowVal {
        let prev_module = std::mem::replace(&mut self.module_stack, def.module_scope);
        let prev_ret = self.return_acc.take();
        let prev_cycle = self.hit_cycle_or_limit;
        let prev_consumed = std::mem::take(&mut self.stmt_consumed_masks);
        self.hit_cycle_or_limit = false;
        self.call_stack.push(fn_key.to_string());
        let proto_name = self
            .active_protocol
            .clone()
            .unwrap_or_else(|| fn_key.to_string());

        let call_pc = if self.emit_effects && self.fn_has_effects.contains(fn_key) {
            pc
        } else {
            PcState::PUBLIC
        };
        self.visit_stmts(&proto_name, None, &def.body, callee_env, call_pc);
        let prev_emit = self.emit_effects;
        self.emit_effects = false;
        self.eval_tail_stmt_return(&def.body, callee_env, call_pc);
        self.emit_effects = prev_emit;

        self.call_stack.pop();
        let hit_cycle = self.hit_cycle_or_limit;
        let ret = self.return_acc.take().unwrap_or_else(FlowVal::public);
        self.return_acc = prev_ret;
        self.hit_cycle_or_limit = prev_cycle || hit_cycle;
        self.stmt_consumed_masks = prev_consumed;
        self.module_stack = prev_module;

        // Only cache summaries when no cycle/limit, no secret pc taint, and no closure args.
        if !hit_cycle && !call_pc.is_secret() && !has_closure_arg {
            self.summary_cache.insert(cache_key, ret.clone());
        }
        ret
    }

    fn eval_tail_stmt_return(
        &mut self,
        stmts: &[Spanned<Stmt>],
        env: &ScopeEnv,
        pc: PcState<'_>,
    ) {
        let Some(last) = stmts.last() else {
            return;
        };
        match &last.node {
            Stmt::Expr(e) => {
                let val = self.eval_expr_val(&e.node, env, pc);
                self.record_return(val);
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let cond_val = self.eval_expr_val(&cond.node, env, pc);
                let branch_pc = join_pc(pc, &cond_val, &cond.node, env);
                self.eval_tail_stmt_return(then_branch, env, branch_pc.as_ref());
                if let Some(eb) = else_branch {
                    self.eval_tail_stmt_return(eb, env, branch_pc.as_ref());
                }
            }
            Stmt::Match { scrutinee, arms } => {
                let scrut_val = self.eval_expr_val(&scrutinee.node, env, pc);
                let arm_pc = join_pc(pc, &scrut_val, &scrutinee.node, env);
                for (_, arm_body) in arms {
                    self.eval_tail_stmt_return(arm_body, env, arm_pc.as_ref());
                }
            }
            _ => {}
        }
    }

    fn eval_expr_val(&mut self, expr: &Expr, env: &ScopeEnv, pc: PcState<'_>) -> FlowVal {
        let val = match expr {
            Expr::Int(_)
            | Expr::BigInt(_)
            | Expr::Float(_)
            | Expr::Bool(_)
            | Expr::Str(_)
            | Expr::Bits { .. }
            | Expr::HexBytes(_) => FlowVal::public(),

            Expr::Ident(name) => {
                if let Some(existing) = env.get(name) {
                    existing.clone()
                } else if is_secret_name(name) {
                    if self.emit_effects {
                        self.secret_vars.insert(name.clone());
                    }
                    FlowVal::secret(Some(name.clone()))
                } else {
                    FlowVal::public()
                }
            }

            Expr::Call { callee, args, .. } => {
                if is_declassify_callee(&callee.node) {
                    let mut origin = None;
                    for a in args {
                        if let Expr::Ident(id) = &a.value.node {
                            if origin.is_none() {
                                origin = Some(id.clone());
                            }
                            if self.emit_effects && !pc.is_secret() {
                                self.declassified_vars.insert(id.clone());
                            }
                        }
                    }
                    FlowVal::declassified(origin)
                } else {
                    let scope = self.module_stack.clone();
                    // Check direct lambda IIFE and local/param bindings BEFORE user_fns
                    // and builtin hiding allowlists so local lambdas shadow builtins.
                    if let Expr::Lambda { params, body } = &callee.node {
                        let def = ClosureDef {
                            params: params.clone(),
                            body: body.clone(),
                            captured_env: env.clone(),
                            module_scope: scope,
                        };
                        self.eval_closure_def(None, def, args, env, pc)
                    } else if let Expr::Ident(name) = &callee.node {
                        if let Some(&cid) = env.closures.get(name) {
                            self.eval_closure_call(cid, args, env, pc)
                        } else if env.locally_bound.contains(name) {
                            // Non-closure local/param binding shadows builtins: propagate
                            // both the callee's own taint and all argument taint.
                            let mut result = env.get(name).cloned().unwrap_or_else(FlowVal::public);
                            for a in args {
                                let av = self.eval_expr_val(&a.value.node, env, pc);
                                result = FlowVal::join(&result, &av);
                            }
                            result
                        } else if let Some(fn_key) = self.resolve_user_fn(&callee.node, &scope) {
                            self.eval_user_fn_call(&fn_key, args, env, pc)
                        } else if self.is_shadowed_by_user_def(&callee.node, &scope) {
                            let mut result = FlowVal::public();
                            for a in args {
                                let av = self.eval_expr_val(&a.value.node, env, pc);
                                result = FlowVal::join(&result, &av);
                            }
                            result
                        } else if self.is_effective_xor_bytes_callee(&callee.node, env, &scope)
                            && args.len() == 2
                        {
                            self.eval_masked_binary(
                                &args[0].value.node,
                                &args[1].value.node,
                                false,
                                env,
                                pc,
                                &scope,
                            )
                        } else if self.is_effective_hiding_callee(&callee.node, env, &scope) {
                            FlowVal::public()
                        } else {
                            let mut result = FlowVal::public();
                            for a in args {
                                let av = self.eval_expr_val(&a.value.node, env, pc);
                                result = FlowVal::join(&result, &av);
                            }
                            result
                        }
                    } else if let Some(fn_key) = self.resolve_user_fn(&callee.node, &scope) {
                        self.eval_user_fn_call(&fn_key, args, env, pc)
                    } else if self.is_shadowed_by_user_def(&callee.node, &scope) {
                        let mut result = FlowVal::public();
                        for a in args {
                            let av = self.eval_expr_val(&a.value.node, env, pc);
                            result = FlowVal::join(&result, &av);
                        }
                        result
                    } else if self.is_effective_xor_bytes_callee(&callee.node, env, &scope)
                        && args.len() == 2
                    {
                        self.eval_masked_binary(
                            &args[0].value.node,
                            &args[1].value.node,
                            false,
                            env,
                            pc,
                            &scope,
                        )
                    } else if self.is_effective_hiding_callee(&callee.node, env, &scope) {
                        FlowVal::public()
                    } else {
                        // Non-hiding or untrusted module-qualified call propagates secret taint.
                        let mut result = FlowVal::public();
                        for a in args {
                            let av = self.eval_expr_val(&a.value.node, env, pc);
                            result = FlowVal::join(&result, &av);
                        }
                        result
                    }
                }
            }

            Expr::Binary { op, lhs, rhs } => {
                let scope = self.module_stack.clone();
                // Group exponentiation `g^r` hides the exponent ONLY when the base is a
                // verified non-secret group generator and the exponent is non-trivial.
                if *op == BinOp::Pow {
                    let lv = self.eval_expr_val(&lhs.node, env, pc);
                    let rv = self.eval_expr_val(&rhs.node, env, pc);
                    if lv.label() != Label::Secret
                        && self.is_verified_pow_generator(&lhs.node, env)
                        && !is_trivial_scalar_exponent(&rhs.node)
                    {
                        FlowVal::public()
                    } else {
                        FlowVal::join(&lv, &rv)
                    }
                }
                // Elliptic-curve scalar multiplication `G * sk` / `Curve.G * sk` hides `sk`
                // only for verified non-secret EC generators (never `base * secret`).
                else if *op == BinOp::Mul {
                    let lv = self.eval_expr_val(&lhs.node, env, pc);
                    let rv = self.eval_expr_val(&rhs.node, env, pc);
                    if (lv.label() != Label::Secret
                        && self.is_verified_mul_generator(&lhs.node, env)
                        && !is_trivial_scalar_exponent(&rhs.node))
                        || (rv.label() != Label::Secret
                            && self.is_verified_mul_generator(&rhs.node, env)
                            && !is_trivial_scalar_exponent(&lhs.node))
                    {
                        FlowVal::public()
                    } else {
                        FlowVal::join(&lv, &rv)
                    }
                }
                // One-time pad XOR (`m xor k` or `k xor m`) with a fresh single-use mask
                // combined with a distinct non-zero operand hides taint.
                else if *op == BinOp::Xor {
                    self.eval_masked_binary(&lhs.node, &rhs.node, false, env, pc, &scope)
                }
                // Additive blinding (`r + c * sk` as in Schnorr) with a fresh single-use
                // mask combined with a distinct non-zero operand hides taint.
                else if matches!(op, BinOp::Add | BinOp::Sub) {
                    self.eval_masked_binary(&lhs.node, &rhs.node, true, env, pc, &scope)
                } else {
                    let l = self.eval_expr_val(&lhs.node, env, pc);
                    let r = self.eval_expr_val(&rhs.node, env, pc);
                    FlowVal::join(&l, &r)
                }
            }

            Expr::Unary { expr: inner, .. } => self.eval_expr_val(&inner.node, env, pc),

            Expr::Field { base, .. } => self.eval_expr_val(&base.node, env, pc),

            Expr::Index { base, index } => {
                let base_val = self.eval_expr_val(&base.node, env, pc);
                let idx_val = self.eval_expr_val(&index.node, env, pc);
                let projected = match (&base_val, &index.node) {
                    (FlowVal::Tuple(elems), Expr::Int(i)) if *i >= 0 => {
                        elems.get(*i as usize).cloned().unwrap_or(base_val)
                    }
                    _ => base_val,
                };
                FlowVal::join(&projected, &idx_val)
            }

            Expr::Slice { base, start, end } => {
                let mut acc = self.eval_expr_val(&base.node, env, pc);
                if let Some(s) = start {
                    let sv = self.eval_expr_val(&s.node, env, pc);
                    acc = FlowVal::join(&acc, &sv);
                }
                if let Some(e) = end {
                    let ev = self.eval_expr_val(&e.node, env, pc);
                    acc = FlowVal::join(&acc, &ev);
                }
                acc
            }

            Expr::Tuple(items) => FlowVal::Tuple(
                items
                    .iter()
                    .map(|item| self.eval_expr_val(&item.node, env, pc))
                    .collect(),
            ),

            Expr::List(items) | Expr::Set(items) => {
                let mut result = FlowVal::public();
                for item in items {
                    let iv = self.eval_expr_val(&item.node, env, pc);
                    result = FlowVal::join(&result, &iv);
                }
                result
            }

            Expr::Map(entries) => {
                let mut result = FlowVal::public();
                for (k, v) in entries {
                    let kv = self.eval_expr_val(&k.node, env, pc);
                    let vv = self.eval_expr_val(&v.node, env, pc);
                    result = FlowVal::join(&result, &FlowVal::join(&kv, &vv));
                }
                result
            }

            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                let cond_val = self.eval_expr_val(&cond.node, env, pc);
                let branch_pc = join_pc(pc, &cond_val, &cond.node, env);
                let base_consumed = self.stmt_consumed_masks.clone();
                let t = self.eval_expr_val(&then_expr.node, env, branch_pc.as_ref());
                let then_consumed = std::mem::replace(&mut self.stmt_consumed_masks, base_consumed);
                let e = self.eval_expr_val(&else_expr.node, env, branch_pc.as_ref());
                self.stmt_consumed_masks.extend(then_consumed);
                FlowVal::join(&t, &e)
            }

            Expr::Range { start, end, .. } => {
                let sv = self.eval_expr_val(&start.node, env, pc);
                let ev = self.eval_expr_val(&end.node, env, pc);
                FlowVal::join(&sv, &ev)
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
                let iter_val = self.eval_expr_val(&iter.node, env, pc);
                let mut comp_pc = join_pc(pc, &iter_val, &iter.node, env);
                let mut comp_env = env.clone();
                let elem_bind = iter_val
                    .as_scalar()
                    .apply_pc(comp_pc.label, comp_pc.origin.as_deref());
                let prev_emit = self.emit_effects;
                let prev_consumed = std::mem::take(&mut self.stmt_consumed_masks);
                self.emit_effects = false;
                self.bind_pattern_val(var, &elem_bind, &mut comp_env, true);
                if let Some(f) = filter {
                    let fv = self.eval_expr_val(&f.node, &comp_env, comp_pc.as_ref());
                    comp_pc = join_pc(comp_pc.as_ref(), &fv, &f.node, &comp_env);
                }
                let ev = self.eval_expr_val(&elem.node, &comp_env, comp_pc.as_ref());
                self.stmt_consumed_masks = prev_consumed;
                self.emit_effects = prev_emit;
                ev
            }

            Expr::Lambda { params, body } => {
                let mut lam_env = env.clone();
                for p in params {
                    lam_env.set_overwrite(p.name.clone(), FlowVal::public());
                    self.mark_param_metadata(p, &mut lam_env);
                }
                let prev_emit = self.emit_effects;
                let prev_consumed = std::mem::take(&mut self.stmt_consumed_masks);
                self.emit_effects = false;
                let res = match body {
                    LambdaBody::Expr(e) => self.eval_expr_val(&e.node, &lam_env, pc),
                    LambdaBody::Block(stmts) => {
                        let prev_ret = self.return_acc.take();
                        self.visit_stmts("<lambda>", None, stmts, &mut lam_env, pc);
                        self.eval_tail_stmt_return(stmts, &lam_env, pc);
                        let ret = self.return_acc.take().unwrap_or_else(FlowVal::public);
                        self.return_acc = prev_ret;
                        ret
                    }
                };
                self.stmt_consumed_masks = prev_consumed;
                self.emit_effects = prev_emit;
                res
            }

            Expr::Card(_) | Expr::Prob(_) | Expr::Realizes { .. } | Expr::Indiff { .. } => {
                FlowVal::public()
            }

            Expr::InlineSample(_) => FlowVal::secret(None),
        };
        val.apply_pc(pc.label, pc.origin)
    }

    fn eval_masked_binary(
        &mut self,
        lhs: &Expr,
        rhs: &Expr,
        direct_only: bool,
        env: &ScopeEnv,
        pc: PcState<'_>,
        scope: &[String],
    ) -> FlowVal {
        let lhs_mask = if direct_only {
            direct_fresh_mask_name(lhs, env, &self.stmt_consumed_masks)
        } else {
            self.find_fresh_mask_name(lhs, env, scope)
        };
        let rhs_mask = if direct_only {
            direct_fresh_mask_name(rhs, env, &self.stmt_consumed_masks)
        } else {
            self.find_fresh_mask_name(rhs, env, scope)
        };
        let lhs_hides = lhs_mask
            .as_deref()
            .is_some_and(|m| !is_zero_expr_in_env(rhs, env) && !expr_contains_ident(rhs, m));
        let rhs_hides = rhs_mask
            .as_deref()
            .is_some_and(|m| !is_zero_expr_in_env(lhs, env) && !expr_contains_ident(lhs, m));
        if lhs_hides || rhs_hides {
            if lhs_hides {
                if let Some(m) = lhs_mask {
                    self.stmt_consumed_masks.insert(m);
                }
            }
            if rhs_hides {
                if let Some(m) = rhs_mask {
                    self.stmt_consumed_masks.insert(m);
                }
            }
            FlowVal::public()
        } else {
            let l = self.eval_expr_val(lhs, env, pc);
            let r = self.eval_expr_val(rhs, env, pc);
            FlowVal::join(&l, &r)
        }
    }

    fn find_fresh_mask_name(&self, expr: &Expr, env: &ScopeEnv, scope: &[String]) -> Option<String> {
        match expr {
            Expr::Ident(name)
                if env.fresh_masks.contains(name) && !self.stmt_consumed_masks.contains(name) =>
            {
                Some(name.clone())
            }
            Expr::Unary { expr: inner, .. } => self.find_fresh_mask_name(&inner.node, env, scope),
            Expr::Index { base, .. } | Expr::Slice { base, .. } | Expr::Field { base, .. } => {
                self.find_fresh_mask_name(&base.node, env, scope)
            }
            Expr::Call { callee, args, .. } => {
                // Output of a non-shadowed trusted PRF/hash/KDF keyed by a fresh mask
                // is a valid single-use OTP pad (never `H(0)` with no fresh mask).
                if self.is_effective_hiding_callee(&callee.node, env, scope) {
                    args.iter()
                        .find_map(|a| self.find_fresh_mask_name(&a.value.node, env, scope))
                } else {
                    None
                }
            }
            _ => None,
        }
    }
}

fn join_label(a: Label, b: Label) -> Label {
    match (a, b) {
        (Label::Secret, _) | (_, Label::Secret) => Label::Secret,
        (Label::Declassified, _) | (_, Label::Declassified) => Label::Declassified,
        (Label::Public, Label::Public) => Label::Public,
    }
}

fn join_pc(pc: PcState<'_>, cond_val: &FlowVal, cond_expr: &Expr, env: &ScopeEnv) -> OwnedPc {
    if pc.is_secret() {
        return OwnedPc {
            label: Label::Secret,
            origin: pc.origin.map(str::to_string),
        };
    }
    if cond_val.label() == Label::Secret {
        let origin = cond_val
            .secret_origin()
            .map(str::to_string)
            .or_else(|| primary_secret_var(cond_expr, env));
        return OwnedPc {
            label: Label::Secret,
            origin,
        };
    }
    OwnedPc {
        label: Label::Public,
        origin: None,
    }
}

fn join_owned_pc(a: &OwnedPc, b: &OwnedPc) -> OwnedPc {
    if a.label == Label::Secret {
        OwnedPc {
            label: Label::Secret,
            origin: a.origin.clone().or_else(|| b.origin.clone()),
        }
    } else if b.label == Label::Secret {
        OwnedPc {
            label: Label::Secret,
            origin: b.origin.clone(),
        }
    } else {
        OwnedPc {
            label: Label::Public,
            origin: None,
        }
    }
}

fn join_opt_pc(existing: Option<&OwnedPc>, next: &OwnedPc) -> OwnedPc {
    match existing {
        Some(prev) => join_owned_pc(prev, next),
        None => OwnedPc {
            label: next.label,
            origin: next.origin.clone(),
        },
    }
}

fn merge_env(target: &mut ScopeEnv, branch: &ScopeEnv) {
    for (k, v) in &branch.labels {
        let merged = match target.labels.get(k) {
            Some(existing) => FlowVal::join(existing, v),
            None => v.clone(),
        };
        target.labels.insert(k.clone(), merged);
    }
    target
        .fresh_masks
        .retain(|m| branch.fresh_masks.contains(m));
    target
        .known_zero
        .retain(|z| branch.known_zero.contains(z));
    target
        .locally_bound
        .extend(branch.locally_bound.iter().cloned());
    target
        .group_owners
        .retain(|g| branch.group_owners.contains(g));
    target
        .group_generators
        .retain(|g| branch.group_generators.contains(g));
    target
        .trusted_crypto_owners
        .retain(|t| branch.trusted_crypto_owners.contains(t));
    target
        .closures
        .retain(|k, v| branch.closures.get(k) == Some(v));
}

fn retarget_secret_origin(val: &FlowVal, origin: Option<&str>) -> FlowVal {
    match val {
        FlowVal::Scalar(Label::Secret, orig) => {
            FlowVal::Scalar(Label::Secret, origin.map(str::to_string).or_else(|| orig.clone()))
        }
        FlowVal::Tuple(elems) => FlowVal::Tuple(
            elems
                .iter()
                .map(|el| retarget_secret_origin(el, origin))
                .collect(),
        ),
        other => other.clone(),
    }
}

fn pick_span(primary: Span, fallback: Span) -> Span {
    if primary != Span::default() {
        primary
    } else {
        fallback
    }
}

fn parse_scheme_kind(raw: &str) -> Option<SchemeKind> {
    match raw.trim().to_ascii_lowercase().as_str() {
        "symenc" => Some(SchemeKind::SymEnc),
        "pke" => Some(SchemeKind::PKE),
        "kem" => Some(SchemeKind::KEM),
        "sig" => Some(SchemeKind::Sig),
        "mac" => Some(SchemeKind::MAC),
        "hash" => Some(SchemeKind::Hash),
        "codec" => Some(SchemeKind::Codec),
        "blockcipher" => Some(SchemeKind::BlockCipher),
        "commitment" => Some(SchemeKind::Commitment),
        _ => None,
    }
}

fn is_secret_type(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { path, args } => {
            let head = path.last().map(|s| s.as_str()).unwrap_or("");
            if head == "Secret" || head.starts_with("Secret<") {
                return true;
            }
            args.iter().any(type_arg_is_secret)
        }
        TypeExpr::Array { elem, .. } => is_secret_type(elem),
        TypeExpr::Tuple(xs) => xs.iter().any(is_secret_type),
        TypeExpr::Share { .. } => true,
        _ => false,
    }
}

fn type_arg_is_secret(arg: &TypeArg) -> bool {
    match arg {
        TypeArg::Type(t) => is_secret_type(t),
        TypeArg::Named { value, .. } => type_arg_is_secret(value),
        TypeArg::Expr(_) | TypeArg::Star => false,
    }
}

fn has_secret_param_attr(attrs: &[Attr], param_name: &str) -> bool {
    attrs.iter().any(|a| {
        a.name.eq_ignore_ascii_case("secret")
            && a.args
                .iter()
                .any(|arg| matches!(&arg.value.node, Expr::Ident(id) if id == param_name))
    })
}

fn is_secret_kwarg_name(name: &str) -> bool {
    matches!(
        name.to_ascii_lowercase().as_str(),
        "key" | "k" | "sk" | "secret" | "secret_key" | "private_key" | "nonce" | "seed" | "wit" | "witness"
    )
}

fn nth_positional_arg(args: &[CallArg], idx: usize) -> Option<&CallArg> {
    args.iter().filter(|a| a.name.is_none()).nth(idx)
}

fn collect_param_idents(expr: &Expr, params: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(name) if params.contains(name) => {
            out.insert(name.clone());
        }
        Expr::Unary { expr: inner, .. } => collect_param_idents(&inner.node, params, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_param_idents(&lhs.node, params, out);
            collect_param_idents(&rhs.node, params, out);
        }
        Expr::Field { base, .. } | Expr::Index { base, .. } | Expr::Slice { base, .. } => {
            collect_param_idents(&base.node, params, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_param_idents(&x.node, params, out);
            }
        }
        Expr::IfExpr {
            then_expr,
            else_expr,
            ..
        } => {
            collect_param_idents(&then_expr.node, params, out);
            collect_param_idents(&else_expr.node, params, out);
        }
        _ => {}
    }
}

fn split_callee_owner_path(callee: &Expr) -> Option<(Option<String>, String)> {
    match callee {
        Expr::Ident(name) => Some((None, name.clone())),
        Expr::Field { base, field } => {
            let mut segs = Vec::new();
            let mut cur = &base.node;
            loop {
                match cur {
                    Expr::Ident(name) => {
                        segs.push(name.clone());
                        break;
                    }
                    Expr::Field { base: b, field: f } => {
                        segs.push(f.clone());
                        cur = &b.node;
                    }
                    _ => return None,
                }
            }
            segs.reverse();
            Some((Some(segs.join(".")), field.clone()))
        }
        _ => None,
    }
}

fn lookup_scheme_meta(
    schemes: &BTreeMap<String, SchemeMeta>,
    owner: &str,
) -> Option<SchemeMeta> {
    if let Some(meta) = schemes.get(owner) {
        return Some(*meta);
    }
    let suffix = format!(".{owner}");
    let mut matches = schemes
        .iter()
        .filter(|(qualified, _)| qualified.ends_with(&suffix));
    let (_, first) = matches.next()?;
    if matches.next().is_some() {
        return None;
    }
    Some(*first)
}

fn lookup_scheme_meta_scoped(
    schemes: &BTreeMap<String, SchemeMeta>,
    owner: &str,
    scope: &[String],
) -> Option<SchemeMeta> {
    for depth in (0..=scope.len()).rev() {
        let candidate = if depth == 0 {
            owner.to_string()
        } else {
            format!("{}.{owner}", scope[..depth].join("."))
        };
        if let Some(meta) = schemes.get(&candidate) {
            return Some(*meta);
        }
    }
    lookup_scheme_meta(schemes, owner)
}

/// True when `callee` is a scheme method whose kind semantically blinds its
/// argument (SymEnc/PKE encryption, KEM encapsulation, MAC tagging, hashing,
/// signature creation, commitment). Only consulted when no concrete user-defined
/// method body exists for `callee`.
fn is_scheme_hiding_callee(callee: &Expr, schemes: &BTreeMap<String, SchemeMeta>) -> bool {
    let Some((owner, method)) = split_callee_owner_path(callee) else {
        return false;
    };
    let Some(owner) = owner else {
        return false;
    };
    let Some(meta) = lookup_scheme_meta(schemes, &owner) else {
        return false;
    };
    let role = canonical_method_role(&method);
    match (meta.kind, role) {
        (SchemeKind::SymEnc | SchemeKind::PKE | SchemeKind::BlockCipher, Some("encrypt")) => true,
        (SchemeKind::KEM, Some("encapsulate")) => true,
        (SchemeKind::MAC, Some("tag")) => true,
        (SchemeKind::Hash, Some("hash")) => true,
        (SchemeKind::Sig, Some("sign")) => true,
        (SchemeKind::Commitment, Some("commit")) => true,
        _ => false,
    }
}

fn collect_pattern_idents(pat: &Pattern, out: &mut Vec<String>) {
    match pat {
        Pattern::Ident(s) => out.push(s.clone()),
        Pattern::Tuple(ps) => {
            for p in ps {
                collect_pattern_idents(p, out);
            }
        }
        Pattern::Constructor { args, .. } => {
            for p in args {
                collect_pattern_idents(p, out);
            }
        }
        Pattern::Index { base, .. } | Pattern::Field { base, .. } => out.push(base.clone()),
        Pattern::Wildcard | Pattern::Literal(_) => {}
    }
}

fn is_public_coin_challenge(party: Option<&str>, var: &str) -> bool {
    let is_verifier = matches!(party, Some("V" | "Verifier" | "verifier"));
    let lower = var.to_ascii_lowercase();
    is_verifier && matches!(lower.as_str(), "c" | "e" | "chal" | "challenge")
}

/// Identifies variable names that denote secret cryptographic material by convention.
pub fn is_secret_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    matches!(
        lower.as_str(),
        "sk" | "secret"
            | "key"
            | "k"
            | "r"
            | "nonce"
            | "wit"
            | "witness"
            | "trapdoor"
            | "td"
            | "seed"
            | "priv"
            | "private_key"
            | "secret_key"
    ) || lower.starts_with("sk_")
        || lower.starts_with("k_")
        || lower.starts_with("secret_")
        || lower.starts_with("priv_")
        || lower.starts_with("private_")
        || lower.starts_with("honest_")
        || lower.starts_with("nonce_")
        || lower.starts_with("wit_")
        || lower.starts_with("witness_")
        || lower.starts_with("key_")
        || lower.contains("_secret")
        || lower.ends_with("_sk")
        || lower.ends_with("_priv")
        || lower.ends_with("_nonce")
        || lower.ends_with("_key")
}

fn callee_path(expr: &Expr) -> String {
    match expr {
        Expr::Ident(s) => s.clone(),
        Expr::Field { base, field } => {
            let prefix = callee_path(&base.node);
            if prefix.is_empty() {
                field.clone()
            } else {
                format!("{prefix}.{field}")
            }
        }
        _ => String::new(),
    }
}

fn is_declassify_callee(callee: &Expr) -> bool {
    let path = callee_path(callee);
    let last = path.rsplit('.').next().unwrap_or(&path);
    last.eq_ignore_ascii_case("declassify")
}

fn is_declassify_call(expr: &Expr) -> bool {
    matches!(expr, Expr::Call { callee, .. } if is_declassify_callee(&callee.node))
}

fn is_xor_bytes_callee(callee: &Expr) -> bool {
    let path = callee_path(callee);
    let last = path.rsplit('.').next().unwrap_or(&path);
    last == "xor_bytes"
}

fn is_group_type(ty: &TypeExpr, declared_algebras: &BTreeSet<String>) -> bool {
    match ty {
        TypeExpr::Named { path, .. } => {
            let head = path.last().map(String::as_str).unwrap_or("");
            let full = path.join(".");
            matches!(
                head,
                "Group" | "PrimeOrderGroup" | "CyclicGroup" | "ECGroup" | "Curve" | "EllipticCurve"
            ) || declared_algebras.contains(&full)
                || declared_algebras.contains(head)
        }
        _ => false,
    }
}

fn is_generator_type(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { path, .. } => {
            let head = path.last().map(String::as_str).unwrap_or("");
            matches!(head, "Generator" | "GroupGenerator")
        }
        _ => false,
    }
}

fn is_trusted_crypto_type(ty: &TypeExpr, imported_std_names: &BTreeSet<String>) -> bool {
    match ty {
        TypeExpr::Named { path, .. } => {
            let full = path.join(".");
            let root = path.first().map(String::as_str).unwrap_or("");
            let head = path.last().map(String::as_str).unwrap_or("");
            root == "std"
                || imported_std_names.contains(&full)
                || imported_std_names.contains(head)
                || is_canonical_crypto_namespace(&full)
                || is_canonical_crypto_namespace(head)
        }
        _ => false,
    }
}

fn is_canonical_crypto_namespace(name: &str) -> bool {
    matches!(
        name,
        "AES"
            | "AES128"
            | "AES192"
            | "AES256"
            | "AES_GCM"
            | "AESGCM"
            | "AES_CTR"
            | "AES_CBC"
            | "ChaCha20"
            | "ChaCha20Poly1305"
            | "XChaCha20Poly1305"
            | "AEAD"
            | "HMAC"
            | "HKDF"
            | "KDF"
            | "PRF"
            | "SHA256"
            | "SHA3"
            | "SHA512"
            | "BLAKE3"
            | "Blake3"
            | "Keccak"
            | "ElGamal"
            | "SymEnc"
            | "PKE"
            | "KEM"
            | "Sig"
            | "MAC"
            | "ZKP"
            | "SigmaBullets"
            | "Groth16"
            | "Plonk"
    )
}

fn is_decrypt_or_open_name(lower_last: &str) -> bool {
    lower_last.contains("decrypt")
        || lower_last.starts_with("dec_")
        || lower_last.ends_with("_dec")
        || (lower_last.contains("_dec_") && !lower_last.starts_with("partial_dec"))
        || matches!(lower_last, "dec" | "sdec" | "adec")
        || lower_last.contains("open")
        || lower_last.contains("unwrap")
        || lower_last.contains("unseal")
}

#[allow(dead_code)]
fn is_hiding_callee(callee: &Expr, schemes: &BTreeMap<String, SchemeMeta>) -> bool {
    if let Some((Some(owner), _)) = split_callee_owner_path(callee) {
        if owner != "std"
            && !owner.starts_with("std.")
            && !is_canonical_crypto_namespace(&owner)
            && !is_scheme_hiding_callee(callee, schemes)
        {
            return false;
        }
    }
    is_hiding_callee_name(callee, schemes)
}

fn is_hiding_callee_name(callee: &Expr, schemes: &BTreeMap<String, SchemeMeta>) -> bool {
    if is_scheme_hiding_callee(callee, schemes) {
        return true;
    }
    let path = callee_path(callee);
    let last = path.rsplit('.').next().unwrap_or(&path);
    let lower_path = path.to_ascii_lowercase();
    let lower_last = last.to_ascii_lowercase();

    // Check decrypt/open exclusions BEFORE any `aes`/`chacha`/`aead`/hashing/enc prefixes.
    if is_decrypt_or_open_name(&lower_last) {
        return false;
    }

    // Hashing / ROM / KDF
    if matches!(
        last,
        "H" | "RO" | "Hash" | "SHA256" | "SHA3" | "SHA512" | "BLAKE3" | "Blake3" | "Keccak"
    ) || lower_last.starts_with("sha")
        || lower_last.starts_with("blake")
        || lower_last.starts_with("hash")
        || lower_last.starts_with("kdf")
        || lower_last.starts_with("prf")
        || lower_last.starts_with("hmac")
    {
        return true;
    }

    // Canonical symbolic encryption constructors (`senc`, `aenc`, `PKE_Enc`, `pke_enc`).
    // Only reached when not shadowed by a user-defined `fn`, `scheme`, or local binding.
    if matches!(lower_last.as_str(), "senc" | "aenc" | "pke_enc") {
        return true;
    }

    // Encryption / AEAD / symmetric cipher / threshold combine.
    if lower_last.starts_with("aes")
        || lower_last.starts_with("chacha")
        || lower_last.starts_with("encrypt")
        || lower_last.starts_with("enc_")
        || lower_last.starts_with("seal")
        || lower_last.starts_with("aead")
        || lower_last.starts_with("partial_dec")
        || lower_last.starts_with("combine_dlog")
        || lower_last.starts_with("rerand")
        || lower_last.starts_with("hom_")
        || lower_path.contains("enc.encrypt")
    {
        return true;
    }

    // Commitments / ZKP / Signatures / MACs / Keygen
    if lower_last.starts_with("commit")
        || lower_last == "com"
        || lower_last.starts_with("prove")
        || lower_last.starts_with("sim_prove")
        || lower_last.starts_with("sign")
        || lower_last.starts_with("mac")
        || lower_last.starts_with("tag")
        || lower_path.contains("zkp.prove")
    {
        return true;
    }

    false
}

fn is_mul_generator_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(s) => s == "G",
        Expr::Field { field, .. } => matches!(field.as_str(), "g" | "G"),
        _ => false,
    }
}

fn is_trivial_scalar_exponent(expr: &Expr) -> bool {
    match expr {
        Expr::Int(0 | 1 | -1) => true,
        Expr::BigInt(s) => matches!(s.trim(), "0" | "1" | "-1" | "+1"),
        Expr::Unary {
            op: proofoven_syntax::UnaryOp::Neg,
            expr: inner,
        } => match &inner.node {
            Expr::Int(0 | 1) => true,
            Expr::BigInt(s) => matches!(s.trim(), "0" | "1"),
            _ => false,
        },
        _ => false,
    }
}

fn is_zero_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Int(0) => true,
        Expr::BigInt(s) => {
            let t = s.trim();
            !t.is_empty() && t.chars().all(|c| c == '0' || c == '_')
        }
        Expr::Float(f) => *f == 0.0,
        Expr::HexBytes(bs) => bs.iter().all(|&b| b == 0),
        Expr::Bits { raw, .. } => {
            let t = raw.trim().trim_start_matches("0x").trim_start_matches("0b");
            !t.is_empty() && t.chars().all(|c| c == '0' || c == '_')
        }
        Expr::Unary {
            op: proofoven_syntax::UnaryOp::Neg,
            expr: inner,
        } => is_zero_expr(&inner.node),
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Add | BinOp::Sub | BinOp::Xor => {
                (is_zero_expr(&lhs.node) && is_zero_expr(&rhs.node))
                    || (matches!(op, BinOp::Sub | BinOp::Xor) && lhs.node == rhs.node)
            }
            BinOp::Mul => is_zero_expr(&lhs.node) || is_zero_expr(&rhs.node),
            _ => false,
        },
        _ => false,
    }
}

fn is_zero_expr_in_env(expr: &Expr, env: &ScopeEnv) -> bool {
    match expr {
        Expr::Ident(name) => env.known_zero.contains(name),
        Expr::Unary {
            op: proofoven_syntax::UnaryOp::Neg,
            expr: inner,
        } => is_zero_expr_in_env(&inner.node, env),
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Add | BinOp::Sub | BinOp::Xor => {
                (is_zero_expr_in_env(&lhs.node, env) && is_zero_expr_in_env(&rhs.node, env))
                    || (matches!(op, BinOp::Sub | BinOp::Xor) && lhs.node == rhs.node)
            }
            BinOp::Mul => is_zero_expr_in_env(&lhs.node, env) || is_zero_expr_in_env(&rhs.node, env),
            _ => false,
        },
        _ => is_zero_expr(expr),
    }
}

fn expr_contains_ident(expr: &Expr, target: &str) -> bool {
    match expr {
        Expr::Ident(name) => name == target,
        Expr::Unary { expr: inner, .. }
        | Expr::Card(inner)
        | Expr::Prob(inner)
        | Expr::InlineSample(inner) => expr_contains_ident(&inner.node, target),
        Expr::Binary { lhs, rhs, .. } => {
            expr_contains_ident(&lhs.node, target) || expr_contains_ident(&rhs.node, target)
        }
        Expr::Field { base, .. } => expr_contains_ident(&base.node, target),
        Expr::Index { base, index } => {
            expr_contains_ident(&base.node, target) || expr_contains_ident(&index.node, target)
        }
        Expr::Slice { base, start, end } => {
            expr_contains_ident(&base.node, target)
                || start.as_ref().is_some_and(|s| expr_contains_ident(&s.node, target))
                || end.as_ref().is_some_and(|e| expr_contains_ident(&e.node, target))
        }
        Expr::Call { callee, args, .. } => {
            expr_contains_ident(&callee.node, target)
                || args.iter().any(|a| expr_contains_ident(&a.value.node, target))
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            xs.iter().any(|x| expr_contains_ident(&x.node, target))
        }
        Expr::Map(entries) => entries.iter().any(|(k, v)| {
            expr_contains_ident(&k.node, target) || expr_contains_ident(&v.node, target)
        }),
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_contains_ident(&cond.node, target)
                || expr_contains_ident(&then_expr.node, target)
                || expr_contains_ident(&else_expr.node, target)
        }
        Expr::Range { start, end, .. } => {
            expr_contains_ident(&start.node, target) || expr_contains_ident(&end.node, target)
        }
        Expr::ListComp {
            elem, iter, filter, ..
        }
        | Expr::SetComp {
            elem, iter, filter, ..
        } => {
            expr_contains_ident(&elem.node, target)
                || expr_contains_ident(&iter.node, target)
                || filter.as_ref().is_some_and(|f| expr_contains_ident(&f.node, target))
        }
        Expr::Lambda { body, .. } => match body {
            LambdaBody::Expr(e) => expr_contains_ident(&e.node, target),
            LambdaBody::Block(_) => false,
        },
        _ => false,
    }
}

fn direct_fresh_mask_name(
    expr: &Expr,
    env: &ScopeEnv,
    consumed: &BTreeSet<String>,
) -> Option<String> {
    match expr {
        Expr::Ident(name) if env.fresh_masks.contains(name) && !consumed.contains(name) => {
            Some(name.clone())
        }
        _ => None,
    }
}

fn collect_declassified_idents(expr: &Expr) -> Vec<String> {
    let mut out = Vec::new();
    if let Expr::Call { callee, args, .. } = expr {
        if is_declassify_callee(&callee.node) {
            for a in args {
                if let Expr::Ident(id) = &a.value.node {
                    out.push(id.clone());
                }
            }
        }
    }
    out
}

fn primary_secret_var(expr: &Expr, env: &ScopeEnv) -> Option<String> {
    match expr {
        Expr::Ident(name) => {
            if env.get_label(name) == Some(Label::Secret)
                || (env.get(name).is_none() && is_secret_name(name))
            {
                Some(name.clone())
            } else {
                None
            }
        }
        Expr::Unary { expr: inner, .. } => primary_secret_var(&inner.node, env),
        Expr::Binary { lhs, rhs, .. } => {
            primary_secret_var(&lhs.node, env).or_else(|| primary_secret_var(&rhs.node, env))
        }
        Expr::Field { base, .. } | Expr::Index { base, .. } | Expr::Slice { base, .. } => {
            primary_secret_var(&base.node, env)
        }
        Expr::Call { args, .. } => args
            .iter()
            .find_map(|a| primary_secret_var(&a.value.node, env)),
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => primary_secret_var(&cond.node, env)
            .or_else(|| primary_secret_var(&then_expr.node, env))
            .or_else(|| primary_secret_var(&else_expr.node, env)),
        _ => None,
    }
}

fn expr_short_name(expr: &Expr) -> String {
    match expr {
        Expr::Ident(s) => s.clone(),
        Expr::Field { base, field } => format!("{}.{field}", expr_short_name(&base.node)),
        Expr::Call { callee, .. } => format!("{}(...)", callee_path(&callee.node)),
        _ => "<secret_expr>".to_string(),
    }
}
