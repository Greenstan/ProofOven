use proofoven_ir::call_schema::{hiding_key_arg_indices, resolve_call_args_aead_flex};
use proofoven_ir::scheme_roles::{
    classify_stdlib_bare_fn, classify_stdlib_owner, resolve_call_schema, scheme_info_to_role,
    PrimitiveRole,
};
use proofoven_ir::schemes::{canonical_method_role, SchemeInfo, SchemeKind};
use proofoven_ir::TypedIr;
use proofoven_syntax::{
    Attr, BinOp, CallArg, Expr, LambdaBody, Param, Pattern, ProtoStmt, SourceFile, Span, Spanned,
    Stmt, TopDecl, TypeArg, TypeExpr, UnaryOp,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

const MAX_SUMMARY_CALL_DEPTH: usize = 8;
const MAX_LOOP_FIXPOINT_ITERS: usize = 64;
const MAX_ALIAS_HOPS: usize = 8;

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
/// dependencies, early-termination (`abort`/`verify`/`assert`) flows, first-class
/// closures/function references, field-sensitive tuples/structs/maps, import
/// aliases, and interprocedural user `fn` / `scheme` method summaries through
/// protocol rounds and `zk_tx` blocks. Taint is removed only when values are
/// genuinely hidden by a verified canonical cryptographic primitive (with a
/// valid key argument), verified group exponentiation (full-domain scalar),
/// single-use one-time pad masking, or explicit unshadowed `declassify(...)`,
/// and `E_INFOFLOW_SECRET_LEAK` is flagged with exact source spans on leaks to
/// `send`, `output`, or `leak` sinks.
pub fn check_infoflow(source: &SourceFile, ir: &TypedIr) -> InfoFlowReport {
    let mut analyzer = InfoFlowAnalyzer::default();
    for scheme in &ir.schemes {
        if scheme.effective_kind.is_some() || scheme.is_aead {
            analyzer
                .schemes
                .insert(scheme.qualified_name.clone(), scheme.clone());
        }
    }

    analyzer.has_non_fn_entry_decl = contains_non_fn_entry_decl(&source.items);

    // Index all imports, constants, type aliases, structs, algebras, schemes,
    // and user-defined functions before analyzing any protocol or function body.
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
enum FlowKind {
    Scalar(Label, Option<String>),
    Tuple(Vec<FlowVal>),
    Record(BTreeMap<String, FlowVal>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct FlowVal {
    kind: FlowKind,
    /// Resolved user-defined function paths carried by this value.
    fn_refs: BTreeSet<String>,
    /// Closure definition IDs carried by this value.
    closures: BTreeSet<usize>,
    /// Active fresh-mask identifier when this value directly represents an OTP mask.
    mask_id: Option<String>,
    /// Statically known zero value (disqualifies vacuous keys and OTP operands).
    is_known_zero: bool,
    /// Statically known constant literal or `const` binding (disqualifies weak keys).
    is_known_constant: bool,
    /// Verified group generator provenance (e.g. `h = G.g`, generator-typed param).
    is_verified_generator: bool,
    /// Value was narrowed, bit-masked, shifted, modulo-reduced, compared, or branched.
    is_narrowed: bool,
}

impl FlowVal {
    fn scalar(lbl: Label, origin: Option<String>) -> Self {
        Self {
            kind: FlowKind::Scalar(lbl, origin),
            fn_refs: BTreeSet::new(),
            closures: BTreeSet::new(),
            mask_id: None,
            is_known_zero: false,
            is_known_constant: false,
            is_verified_generator: false,
            is_narrowed: false,
        }
    }

    fn public() -> Self {
        Self::scalar(Label::Public, None)
    }

    fn public_const(is_zero: bool) -> Self {
        Self {
            is_known_zero: is_zero,
            is_known_constant: true,
            ..Self::public()
        }
    }

    fn secret(origin: Option<String>) -> Self {
        Self::scalar(Label::Secret, origin)
    }

    fn declassified(origin: Option<String>) -> Self {
        Self::scalar(Label::Declassified, origin)
    }

    fn tuple(elems: Vec<FlowVal>) -> Self {
        Self {
            kind: FlowKind::Tuple(elems),
            fn_refs: BTreeSet::new(),
            closures: BTreeSet::new(),
            mask_id: None,
            is_known_zero: false,
            is_known_constant: false,
            is_verified_generator: false,
            is_narrowed: false,
        }
    }

    fn record(fields: BTreeMap<String, FlowVal>) -> Self {
        Self {
            kind: FlowKind::Record(fields),
            fn_refs: BTreeSet::new(),
            closures: BTreeSet::new(),
            mask_id: None,
            is_known_zero: false,
            is_known_constant: false,
            is_verified_generator: false,
            is_narrowed: false,
        }
    }

    fn with_fn_ref(fn_key: String) -> Self {
        let mut v = Self::public();
        v.fn_refs.insert(fn_key);
        v
    }

    fn label(&self) -> Label {
        match &self.kind {
            FlowKind::Scalar(lbl, _) => *lbl,
            FlowKind::Tuple(elems) => elems
                .iter()
                .fold(Label::Public, |acc, el| join_label(acc, el.label())),
            FlowKind::Record(fields) => fields
                .values()
                .fold(Label::Public, |acc, el| join_label(acc, el.label())),
        }
    }

    fn secret_origin(&self) -> Option<&str> {
        match &self.kind {
            FlowKind::Scalar(Label::Secret, origin) => origin.as_deref(),
            FlowKind::Scalar(_, _) => None,
            FlowKind::Tuple(elems) => elems.iter().find_map(Self::secret_origin),
            FlowKind::Record(fields) => fields.values().find_map(Self::secret_origin),
        }
    }

    fn any_origin(&self) -> Option<&str> {
        self.secret_origin().or_else(|| match &self.kind {
            FlowKind::Scalar(_, origin) => origin.as_deref(),
            FlowKind::Tuple(elems) => elems.iter().find_map(Self::any_origin),
            FlowKind::Record(fields) => fields.values().find_map(Self::any_origin),
        })
    }

    fn join_scalar_kind(a: &Self, b: &Self) -> FlowKind {
        let lbl = join_label(a.label(), b.label());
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
        FlowKind::Scalar(lbl, origin)
    }

    fn join(a: &Self, b: &Self) -> Self {
        let kind = match (&a.kind, &b.kind) {
            (FlowKind::Tuple(xs), FlowKind::Tuple(ys)) if xs.len() == ys.len() => FlowKind::Tuple(
                xs.iter()
                    .zip(ys.iter())
                    .map(|(x, y)| Self::join(x, y))
                    .collect(),
            ),
            (FlowKind::Record(xs), FlowKind::Record(ys)) => {
                let mut merged = BTreeMap::new();
                for (k, xv) in xs {
                    if let Some(yv) = ys.get(k) {
                        merged.insert(k.clone(), Self::join(xv, yv));
                    } else {
                        merged.insert(k.clone(), xv.clone());
                    }
                }
                for (k, yv) in ys {
                    if !merged.contains_key(k) {
                        merged.insert(k.clone(), yv.clone());
                    }
                }
                FlowKind::Record(merged)
            }
            _ => Self::join_scalar_kind(a, b),
        };
        let mut fn_refs = a.fn_refs.clone();
        fn_refs.extend(b.fn_refs.iter().cloned());
        let mut closures = a.closures.clone();
        closures.extend(b.closures.iter().copied());
        let mask_id = if a.mask_id.is_some() && a.mask_id == b.mask_id {
            a.mask_id.clone()
        } else {
            None
        };
        let joined_lbl = match &kind {
            FlowKind::Scalar(l, _) => *l,
            FlowKind::Tuple(xs) => xs
                .iter()
                .fold(Label::Public, |acc, el| join_label(acc, el.label())),
            FlowKind::Record(fs) => fs
                .values()
                .fold(Label::Public, |acc, el| join_label(acc, el.label())),
        };
        let is_narrowed = if joined_lbl == Label::Secret {
            a.is_narrowed || b.is_narrowed
        } else {
            false
        };
        Self {
            kind,
            fn_refs,
            closures,
            mask_id,
            is_known_zero: a.is_known_zero && b.is_known_zero,
            is_known_constant: a.is_known_constant && b.is_known_constant,
            is_verified_generator: a.is_verified_generator && b.is_verified_generator,
            is_narrowed,
        }
    }

    fn apply_pc(&self, pc: Label, pc_origin: Option<&str>) -> Self {
        if pc != Label::Secret {
            return self.clone();
        }
        let kind = match &self.kind {
            FlowKind::Scalar(Label::Secret, Some(orig)) => {
                FlowKind::Scalar(Label::Secret, Some(orig.clone()))
            }
            FlowKind::Scalar(_, _) => {
                FlowKind::Scalar(Label::Secret, pc_origin.map(str::to_string))
            }
            FlowKind::Tuple(elems) => FlowKind::Tuple(
                elems
                    .iter()
                    .map(|el| el.apply_pc(pc, pc_origin))
                    .collect(),
            ),
            FlowKind::Record(fields) => FlowKind::Record(
                fields
                    .iter()
                    .map(|(k, v)| (k.clone(), v.apply_pc(pc, pc_origin)))
                    .collect(),
            ),
        };
        Self {
            kind,
            fn_refs: self.fn_refs.clone(),
            closures: self.closures.clone(),
            mask_id: None,
            is_known_zero: self.is_known_zero,
            is_known_constant: false,
            is_verified_generator: false,
            is_narrowed: true,
        }
    }

    fn as_scalar(&self) -> Self {
        let lbl = self.label();
        let origin = match lbl {
            Label::Secret => self.secret_origin().map(str::to_string),
            Label::Declassified => self.any_origin().map(str::to_string),
            Label::Public => None,
        };
        let (fn_refs, closures, is_narrowed) = self.collect_collapsed_meta();
        Self {
            kind: FlowKind::Scalar(lbl, origin),
            fn_refs,
            closures,
            mask_id: match &self.kind {
                FlowKind::Scalar(..) => self.mask_id.clone(),
                _ => None,
            },
            is_known_zero: self.is_known_zero,
            is_known_constant: self.is_known_constant,
            is_verified_generator: self.is_verified_generator,
            is_narrowed: lbl == Label::Secret && (self.is_narrowed || is_narrowed),
        }
    }

    fn collect_collapsed_meta(&self) -> (BTreeSet<String>, BTreeSet<usize>, bool) {
        let mut fns = self.fn_refs.clone();
        let mut cls = self.closures.clone();
        let mut nar = self.is_narrowed;
        match &self.kind {
            FlowKind::Scalar(..) => {}
            FlowKind::Tuple(elems) => {
                for el in elems {
                    let (ef, ec, en) = el.collect_collapsed_meta();
                    fns.extend(ef);
                    cls.extend(ec);
                    nar |= en;
                }
            }
            FlowKind::Record(fields) => {
                for fv in fields.values() {
                    let (ef, ec, en) = fv.collect_collapsed_meta();
                    fns.extend(ef);
                    cls.extend(ec);
                    nar |= en;
                }
            }
        }
        (fns, cls, nar)
    }

    fn has_callable(&self) -> bool {
        !self.fn_refs.is_empty() || !self.closures.is_empty()
    }

    fn any_mask_id_in_tree(&self, out: &mut BTreeSet<String>) {
        if let Some(m) = &self.mask_id {
            out.insert(m.clone());
        }
        match &self.kind {
            FlowKind::Scalar(..) => {}
            FlowKind::Tuple(elems) => {
                for el in elems {
                    el.any_mask_id_in_tree(out);
                }
            }
            FlowKind::Record(fields) => {
                for fv in fields.values() {
                    fv.any_mask_id_in_tree(out);
                }
            }
        }
    }

    fn cache_key(&self) -> LabelKey {
        match &self.kind {
            FlowKind::Scalar(lbl, _) => LabelKey::Scalar(
                *lbl,
                self.is_known_zero,
                self.is_known_constant,
                self.is_narrowed,
                self.is_verified_generator,
            ),
            FlowKind::Tuple(elems) => {
                LabelKey::Tuple(elems.iter().map(Self::cache_key).collect())
            }
            FlowKind::Record(fields) => LabelKey::Record(
                fields
                    .iter()
                    .map(|(k, v)| (k.clone(), v.cache_key()))
                    .collect(),
            ),
        }
    }

    fn with_label_only(&self, lbl: Label, origin: Option<String>) -> Self {
        Self {
            kind: FlowKind::Scalar(lbl, origin),
            fn_refs: self.fn_refs.clone(),
            closures: self.closures.clone(),
            mask_id: None,
            is_known_zero: false,
            is_known_constant: false,
            is_verified_generator: false,
            is_narrowed: lbl == Label::Secret && self.is_narrowed,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum LabelKey {
    Scalar(Label, bool, bool, bool, bool),
    Tuple(Vec<LabelKey>),
    Record(Vec<(String, LabelKey)>),
}

#[derive(Debug, Clone)]
struct UserFnDef {
    params: Vec<Param>,
    body: Vec<Spanned<Stmt>>,
    module_scope: Vec<String>,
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

#[derive(Debug, Clone, PartialEq, Eq)]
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
    fixpoint_epoch: usize,
}

struct BlockOutcome {
    terminated: bool,
    term_pc: Option<OwnedPc>,
    abort_pc: Option<OwnedPc>,
}

impl BlockOutcome {
    fn normal() -> Self {
        Self {
            terminated: false,
            term_pc: None,
            abort_pc: None,
        }
    }
}

#[derive(Default)]
struct InfoFlowAnalyzer {
    secret_vars: BTreeSet<String>,
    declassified_vars: BTreeSet<String>,
    findings: Vec<InfoFlowFinding>,
    seen_findings: BTreeSet<(String, String, String, String, usize, usize)>,
    schemes: BTreeMap<String, SchemeInfo>,
    declared_algebras: BTreeSet<String>,
    /// Scoped import aliases (`module_scope -> local_alias -> full_path`).
    scoped_import_aliases: BTreeMap<Vec<String>, BTreeMap<String, Vec<String>>>,
    /// Scoped `std.*` imported leaf names (`module_scope -> names`).
    scoped_imported_std_names: BTreeMap<Vec<String>, BTreeSet<String>>,
    /// Top-level & module `const` definitions (`qualified_name -> (ty, expr, scope)`).
    const_defs: BTreeMap<String, (Option<TypeExpr>, Expr, Vec<String>)>,
    /// Type alias definitions (`qualified_name -> (target, scope)`).
    type_aliases: BTreeMap<String, (TypeExpr, Vec<String>)>,
    /// Struct definitions (`qualified_name -> (fields, scope)`).
    struct_defs: BTreeMap<String, (Vec<(String, TypeExpr)>, Vec<String>)>,
    user_fns: BTreeMap<String, UserFnDef>,
    fn_has_effects: BTreeSet<String>,
    fn_may_sink: BTreeSet<String>,
    fn_may_abort: BTreeSet<String>,
    user_schemes: BTreeSet<String>,
    user_scheme_short_names: BTreeSet<String>,
    closure_defs: Vec<ClosureDef>,
    module_stack: Vec<String>,
    call_stack: Vec<String>,
    closure_call_stack: Vec<usize>,
    const_eval_stack: BTreeSet<String>,
    summary_cache: BTreeMap<(String, Vec<LabelKey>), FlowVal>,
    stmt_consumed_masks: BTreeSet<String>,
    expr_read_masks: BTreeSet<String>,
    active_protocol: Option<String>,
    emit_effects: bool,
    hit_cycle_or_limit: bool,
    return_acc: Option<FlowVal>,
    call_term_pc: Option<OwnedPc>,
    current_span: Span,
    has_non_fn_entry_decl: bool,
    in_loop_fixpoint: usize,
    fixpoint_epoch_counter: usize,
    current_fixpoint_epoch: usize,
    next_mask_uid: usize,
    published_public_coins: BTreeSet<(String, String)>,
}

#[derive(Debug, Default, Clone, PartialEq, Eq)]
struct ScopeEnv {
    labels: BTreeMap<String, FlowVal>,
    /// Fresh mask identifiers already consumed or revealed in this execution path.
    spent_masks: BTreeSet<String>,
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
    /// Local/param public-key crypto instances (e.g. `ElGamal`, `PKE`).
    pk_crypto_owners: BTreeSet<String>,
    /// Lexical closure definitions bound to local variables or parameters.
    closures: BTreeMap<String, usize>,
}

impl ScopeEnv {
    fn set_overwrite(&mut self, name: impl Into<String>, val: FlowVal) {
        let name = name.into();
        self.known_zero.remove(&name);
        self.group_owners.remove(&name);
        self.group_generators.remove(&name);
        self.trusted_crypto_owners.remove(&name);
        self.pk_crypto_owners.remove(&name);
        self.closures.remove(&name);
        self.locally_bound.insert(name.clone());
        if val.is_known_zero {
            self.known_zero.insert(name.clone());
        }
        if val.is_verified_generator {
            self.group_generators.insert(name.clone());
        }
        if let Some(&cid) = val.closures.iter().next() {
            if val.closures.len() == 1 && val.fn_refs.is_empty() {
                self.closures.insert(name.clone(), cid);
            }
        }
        self.labels.insert(name, val);
    }

    fn get(&self, name: &str) -> Option<&FlowVal> {
        self.labels.get(name)
    }

    fn get_label(&self, name: &str) -> Option<Label> {
        self.labels.get(name).map(FlowVal::label)
    }

    fn is_mask_active(&self, id: &str, stmt_consumed: &BTreeSet<String>) -> bool {
        !self.spent_masks.contains(id) && !stmt_consumed.contains(id)
    }
}

impl InfoFlowAnalyzer {
    fn index_top_decls(&mut self, decls: &[Spanned<TopDecl>], prefix: &[String]) {
        for item in decls {
            match &item.node {
                TopDecl::Import(items) => {
                    let scope_key = prefix.to_vec();
                    for imp in items {
                        if imp.path.is_empty() {
                            continue;
                        }
                        let is_std = imp.path.first().map(String::as_str) == Some("std");
                        if imp.group.is_empty() {
                            let local = imp
                                .alias
                                .clone()
                                .or_else(|| imp.path.last().cloned())
                                .unwrap_or_default();
                            if !local.is_empty() {
                                self.scoped_import_aliases
                                    .entry(scope_key.clone())
                                    .or_default()
                                    .insert(local.clone(), imp.path.clone());
                                if is_std {
                                    self.scoped_imported_std_names
                                        .entry(scope_key.clone())
                                        .or_default()
                                        .insert(local);
                                }
                            }
                        } else {
                            for g in &imp.group {
                                let mut full = imp.path.clone();
                                full.push(g.clone());
                                self.scoped_import_aliases
                                    .entry(scope_key.clone())
                                    .or_default()
                                    .insert(g.clone(), full);
                                if is_std {
                                    self.scoped_imported_std_names
                                        .entry(scope_key.clone())
                                        .or_default()
                                        .insert(g.clone());
                                }
                            }
                        }
                    }
                }
                TopDecl::Const { name, ty, value } => {
                    let mut full = prefix.to_vec();
                    full.push(name.clone());
                    let qname = full.join(".");
                    self.const_defs
                        .insert(qname, (ty.clone(), value.node.clone(), prefix.to_vec()));
                }
                TopDecl::TypeAlias { name, target, .. } => {
                    if let Some(ty) = target {
                        let mut full = prefix.to_vec();
                        full.push(name.clone());
                        let qname = full.join(".");
                        self.type_aliases.insert(qname, (ty.clone(), prefix.to_vec()));
                    }
                }
                TopDecl::Struct { name, fields, .. } => {
                    let mut full = prefix.to_vec();
                    full.push(name.clone());
                    let qname = full.join(".");
                    self.struct_defs
                        .insert(qname, (fields.clone(), prefix.to_vec()));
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
                        if let Some((kind, is_aead)) =
                            kinds.iter().find_map(|k| parse_scheme_kind_and_aead(k))
                        {
                            self.schemes.insert(
                                qname.clone(),
                                SchemeInfo {
                                    name: name.clone(),
                                    qualified_name: qname,
                                    span: item.span,
                                    inferred_kind: None,
                                    declared_kinds: vec![kind],
                                    legacy_bounds: Vec::new(),
                                    is_aead,
                                    strict_contract: false,
                                    effective_kind: Some(kind),
                                    applicable_notions: Vec::new(),
                                    methods: Vec::new(),
                                    roles: None,
                                    probabilistic_encrypt: false,
                                    one_way: false,
                                    allow_missing_inverse: false,
                                    no_auto_test: false,
                                    auto_test_trials: None,
                                    correctness_delta: None,
                                    contract_diags: Vec::new(),
                                    body_warnings: Vec::new(),
                                },
                            );
                        }
                    }
                    self.index_top_decls(body, &next);
                }
                TopDecl::SchemeAlias { name, .. } => {
                    let mut full = prefix.to_vec();
                    full.push(name.clone());
                    self.user_schemes.insert(full.join("."));
                    self.user_scheme_short_names.insert(name.clone());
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

    // -----------------------------------------------------------------------
    // Scoped Import Alias, Constant, Type Alias & Struct Resolution
    // -----------------------------------------------------------------------

    fn lookup_import_alias(&self, name: &str, scope: &[String]) -> Option<&Vec<String>> {
        for depth in (0..=scope.len()).rev() {
            if let Some(map) = self.scoped_import_aliases.get(&scope[..depth]) {
                if let Some(target) = map.get(name) {
                    return Some(target);
                }
            }
        }
        None
    }

    fn is_imported_std_name(&self, name: &str, scope: &[String]) -> bool {
        for depth in (0..=scope.len()).rev() {
            if let Some(set) = self.scoped_imported_std_names.get(&scope[..depth]) {
                if set.contains(name) {
                    return true;
                }
            }
        }
        false
    }

    /// Canonicalizes a dotted path through scoped `import ... as ...` aliases.
    /// Does NOT expand aliases when the root identifier is locally shadowed.
    fn canonicalize_path(&self, path: &str, env: &ScopeEnv, scope: &[String]) -> String {
        if path.is_empty() {
            return String::new();
        }
        let mut cur = path.to_string();
        let mut visited = BTreeSet::new();
        for _ in 0..MAX_ALIAS_HOPS {
            let (root, rest): (String, Option<String>) = match cur.split_once('.') {
                Some((r, t)) => (r.to_string(), Some(t.to_string())),
                None => (cur.clone(), None),
            };
            if env.locally_bound.contains(root.as_str()) {
                break;
            }
            if !visited.insert(root.clone()) {
                break;
            }
            let Some(alias_target) = self.lookup_import_alias(root.as_str(), scope) else {
                break;
            };
            let expanded = alias_target.join(".");
            cur = match rest {
                Some(t) => format!("{expanded}.{t}"),
                None => expanded,
            };
        }
        cur
    }

    fn canonicalize_path_no_env(&self, path: &str, scope: &[String]) -> String {
        let empty = ScopeEnv::default();
        self.canonicalize_path(path, &empty, scope)
    }

    fn resolve_scoped_entry<'a, T>(
        map: &'a BTreeMap<String, T>,
        name: &str,
        scope: &[String],
    ) -> Option<(&'a String, &'a T)> {
        if name.is_empty() {
            return None;
        }
        for depth in (0..=scope.len()).rev() {
            let candidate = if depth == 0 {
                name.to_string()
            } else {
                format!("{}.{name}", scope[..depth].join("."))
            };
            if let Some((k, v)) = map.get_key_value(&candidate) {
                return Some((k, v));
            }
        }
        let suffix = format!(".{name}");
        let mut matches = map.iter().filter(|(k, _)| k.ends_with(&suffix));
        let first = matches.next()?;
        if matches.next().is_some() {
            return None;
        }
        Some(first)
    }

    fn resolve_const_def(
        &self,
        name: &str,
        scope: &[String],
    ) -> Option<(String, Option<TypeExpr>, Expr, Vec<String>)> {
        let canon = self.canonicalize_path_no_env(name, scope);
        let (k, (ty, expr, cscope)) = Self::resolve_scoped_entry(&self.const_defs, name, scope)
            .or_else(|| Self::resolve_scoped_entry(&self.const_defs, &canon, scope))?;
        Some((k.clone(), ty.clone(), expr.clone(), cscope.clone()))
    }

    fn resolve_type_alias(&self, path: &str, scope: &[String]) -> Option<(String, TypeExpr, Vec<String>)> {
        let canon = self.canonicalize_path_no_env(path, scope);
        let (k, (ty, tscope)) = Self::resolve_scoped_entry(&self.type_aliases, path, scope)
            .or_else(|| Self::resolve_scoped_entry(&self.type_aliases, &canon, scope))?;
        Some((k.clone(), ty.clone(), tscope.clone()))
    }

    fn resolve_struct_def(
        &self,
        callee: &Expr,
        env: &ScopeEnv,
        scope: &[String],
    ) -> Option<(String, Vec<(String, TypeExpr)>, Vec<String>)> {
        let path = callee_path(callee);
        if path.is_empty() {
            return None;
        }
        let root = path.split('.').next().unwrap_or(&path);
        if env.locally_bound.contains(root) {
            return None;
        }
        let canon = self.canonicalize_path(&path, env, scope);
        let (k, (fields, sscope)) = Self::resolve_scoped_entry(&self.struct_defs, &path, scope)
            .or_else(|| Self::resolve_scoped_entry(&self.struct_defs, &canon, scope))?;
        Some((k.clone(), fields.clone(), sscope.clone()))
    }

    fn is_secret_type_resolved(
        &self,
        ty: &TypeExpr,
        scope: &[String],
        visited: &mut BTreeSet<String>,
    ) -> bool {
        match ty {
            TypeExpr::Named { path, args } => {
                let full = path.join(".");
                let head = path.last().map(String::as_str).unwrap_or("");
                if head == "Secret" || head.starts_with("Secret<") {
                    return true;
                }
                if args
                    .iter()
                    .any(|a| self.type_arg_is_secret_resolved(a, scope, visited))
                {
                    return true;
                }
                if let Some((akey, target, ascope)) = self.resolve_type_alias(&full, scope) {
                    if visited.insert(format!("alias:{akey}")) {
                        return self.is_secret_type_resolved(&target, &ascope, visited);
                    }
                    return false;
                }
                if let Some((skey, fields, sscope)) =
                    Self::resolve_scoped_entry(&self.struct_defs, &full, scope)
                        .map(|(k, (f, s))| (k.clone(), f.clone(), s.clone()))
                {
                    if visited.insert(format!("struct:{skey}")) {
                        return fields
                            .iter()
                            .any(|(_, fty)| self.is_secret_type_resolved(fty, &sscope, visited));
                    }
                    return false;
                }
                false
            }
            TypeExpr::Array { elem, .. } => self.is_secret_type_resolved(elem, scope, visited),
            TypeExpr::Tuple(xs) => xs
                .iter()
                .any(|t| self.is_secret_type_resolved(t, scope, visited)),
            TypeExpr::Share { .. } => true,
            _ => false,
        }
    }

    fn type_arg_is_secret_resolved(
        &self,
        arg: &TypeArg,
        scope: &[String],
        visited: &mut BTreeSet<String>,
    ) -> bool {
        match arg {
            TypeArg::Type(t) => self.is_secret_type_resolved(t, scope, visited),
            TypeArg::Named { value, .. } => self.type_arg_is_secret_resolved(value, scope, visited),
            TypeArg::Expr(_) | TypeArg::Star => false,
        }
    }

    fn flow_val_for_type(
        &self,
        ty: &TypeExpr,
        origin: &str,
        scope: &[String],
        visited: &mut BTreeSet<String>,
    ) -> FlowVal {
        match ty {
            TypeExpr::Named { path, args } => {
                let full = path.join(".");
                let head = path.last().map(String::as_str).unwrap_or("");
                if head == "Secret" || head.starts_with("Secret<") {
                    return FlowVal::secret(Some(origin.to_string()));
                }
                if let Some((akey, target, ascope)) = self.resolve_type_alias(&full, scope) {
                    if visited.insert(format!("alias:{akey}")) {
                        return self.flow_val_for_type(&target, origin, &ascope, visited);
                    }
                    return FlowVal::public();
                }
                if let Some((skey, fields, sscope)) =
                    Self::resolve_scoped_entry(&self.struct_defs, &full, scope)
                        .map(|(k, (f, s))| (k.clone(), f.clone(), s.clone()))
                {
                    if visited.insert(format!("struct:{skey}")) {
                        let mut field_map = BTreeMap::new();
                        for (fname, fty) in &fields {
                            let mut fv = self.flow_val_for_type(
                                fty,
                                &format!("{origin}.{fname}"),
                                &sscope,
                                visited,
                            );
                            let mut fvis = BTreeSet::new();
                            if fv.label() != Label::Secret
                                && self.is_secret_type_resolved(fty, &sscope, &mut fvis)
                            {
                                fv = FlowVal::secret(Some(format!("{origin}.{fname}")));
                            }
                            field_map.insert(fname.clone(), fv);
                        }
                        visited.remove(&format!("struct:{skey}"));
                        return FlowVal::record(field_map);
                    }
                    return FlowVal::public();
                }
                let mut v = BTreeSet::new();
                if args
                    .iter()
                    .any(|a| self.type_arg_is_secret_resolved(a, scope, &mut v))
                {
                    FlowVal::secret(Some(origin.to_string()))
                } else {
                    FlowVal::public()
                }
            }
            TypeExpr::Tuple(xs) => FlowVal::tuple(
                xs.iter()
                    .enumerate()
                    .map(|(i, t)| self.flow_val_for_type(t, &format!("{origin}.{i}"), scope, visited))
                    .collect(),
            ),
            TypeExpr::Array { elem, .. } => {
                if self.is_secret_type_resolved(elem, scope, visited) {
                    FlowVal::secret(Some(origin.to_string()))
                } else {
                    FlowVal::public()
                }
            }
            TypeExpr::Share { .. } => FlowVal::secret(Some(origin.to_string())),
            _ => FlowVal::public(),
        }
    }

    fn is_group_type_resolved(
        &self,
        ty: &TypeExpr,
        scope: &[String],
        visited: &mut BTreeSet<String>,
    ) -> bool {
        match ty {
            TypeExpr::Named { path, .. } => {
                let head = path.last().map(String::as_str).unwrap_or("");
                let full = path.join(".");
                if matches!(
                    head,
                    "Group"
                        | "PrimeOrderGroup"
                        | "CyclicGroup"
                        | "ECGroup"
                        | "Curve"
                        | "EllipticCurve"
                ) || self.is_declared_algebra(&full)
                    || self.is_declared_algebra(head)
                {
                    return true;
                }
                if let Some((akey, target, ascope)) = self.resolve_type_alias(&full, scope) {
                    if visited.insert(akey) {
                        return self.is_group_type_resolved(&target, &ascope, visited);
                    }
                }
                false
            }
            _ => false,
        }
    }

    fn is_generator_type_resolved(
        &self,
        ty: &TypeExpr,
        scope: &[String],
        visited: &mut BTreeSet<String>,
    ) -> bool {
        match ty {
            TypeExpr::Named { path, .. } => {
                let head = path.last().map(String::as_str).unwrap_or("");
                let full = path.join(".");
                if matches!(head, "Generator" | "GroupGenerator") {
                    return true;
                }
                if let Some((akey, target, ascope)) = self.resolve_type_alias(&full, scope) {
                    if visited.insert(akey) {
                        return self.is_generator_type_resolved(&target, &ascope, visited);
                    }
                }
                false
            }
            _ => false,
        }
    }

    fn is_user_defined_type_or_scheme(&self, canon: &str, scope: &[String]) -> bool {
        let root = canon.split('.').next().unwrap_or(canon);
        let head = canon.rsplit('.').next().unwrap_or(canon);
        if root == "std" {
            return false;
        }
        for depth in (0..=scope.len()).rev() {
            let candidate = if depth == 0 {
                canon.to_string()
            } else {
                format!("{}.{canon}", scope[..depth].join("."))
            };
            if self.user_schemes.contains(&candidate)
                || self.struct_defs.contains_key(&candidate)
            {
                return true;
            }
            if root != canon {
                let root_cand = if depth == 0 {
                    root.to_string()
                } else {
                    format!("{}.{root}", scope[..depth].join("."))
                };
                if self.user_schemes.contains(&root_cand) {
                    return true;
                }
            }
        }
        self.user_scheme_short_names.contains(root)
            || self.user_scheme_short_names.contains(head)
            || self.struct_defs.contains_key(canon)
            || self.struct_defs.contains_key(head)
    }

    fn is_trusted_crypto_type_resolved(
        &self,
        ty: &TypeExpr,
        scope: &[String],
        visited: &mut BTreeSet<String>,
    ) -> bool {
        match ty {
            TypeExpr::Named { path, .. } => {
                let full = path.join(".");
                let canon = self.canonicalize_path_no_env(&full, scope);
                let root = canon.split('.').next().unwrap_or(&canon);
                let head = canon.rsplit('.').next().unwrap_or(&canon);
                if root != "std" && self.is_user_defined_type_or_scheme(&canon, scope) {
                    return false;
                }
                if root == "std"
                    || is_canonical_crypto_namespace(&canon)
                    || is_canonical_crypto_namespace(head)
                {
                    return true;
                }
                if let Some((akey, target, ascope)) = self.resolve_type_alias(&full, scope) {
                    if visited.insert(akey) {
                        return self.is_trusted_crypto_type_resolved(&target, &ascope, visited);
                    }
                }
                false
            }
            _ => false,
        }
    }

    // -----------------------------------------------------------------------
    // Call-Graph Fixpoint: `fn_may_sink`, `fn_may_abort`, `fn_has_effects`
    // -----------------------------------------------------------------------

    fn compute_fn_effects(&mut self) {
        let keys: Vec<String> = self.user_fns.keys().cloned().collect();
        let mut callees_by_fn: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for key in &keys {
            let def = &self.user_fns[key];
            let param_names: BTreeSet<String> = def.params.iter().map(|p| p.name.clone()).collect();
            let mut local_vars = BTreeSet::new();
            let mut has_sink = false;
            let mut has_abort = false;
            let mut has_dynamic_call = false;
            let mut callees = Vec::new();
            self.scan_fn_effects_stmts(
                &def.body,
                &def.module_scope,
                &param_names,
                &mut local_vars,
                &mut has_sink,
                &mut has_abort,
                &mut has_dynamic_call,
                &mut callees,
            );
            if has_sink || has_dynamic_call {
                self.fn_may_sink.insert(key.clone());
            }
            if has_abort {
                self.fn_may_abort.insert(key.clone());
            }
            if has_sink || has_abort || has_dynamic_call {
                self.fn_has_effects.insert(key.clone());
            }
            callees_by_fn.insert(key.clone(), callees);
        }
        loop {
            let mut changed = false;
            for key in &keys {
                let Some(callees) = callees_by_fn.get(key) else {
                    continue;
                };
                if !self.fn_may_sink.contains(key)
                    && callees.iter().any(|c| self.fn_may_sink.contains(c))
                {
                    self.fn_may_sink.insert(key.clone());
                    changed = true;
                }
                if !self.fn_may_abort.contains(key)
                    && callees.iter().any(|c| self.fn_may_abort.contains(c))
                {
                    self.fn_may_abort.insert(key.clone());
                    changed = true;
                }
                if !self.fn_has_effects.contains(key)
                    && (self.fn_may_sink.contains(key)
                        || self.fn_may_abort.contains(key)
                        || callees.iter().any(|c| self.fn_has_effects.contains(c)))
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

    #[allow(clippy::too_many_arguments)]
    fn scan_fn_effects_stmts(
        &self,
        stmts: &[Spanned<Stmt>],
        scope: &[String],
        params: &BTreeSet<String>,
        local_vars: &mut BTreeSet<String>,
        has_sink: &mut bool,
        has_abort: &mut bool,
        has_dynamic_call: &mut bool,
        callees: &mut Vec<String>,
    ) {
        for s in stmts {
            match &s.node {
                Stmt::Output(e) => {
                    *has_sink = true;
                    self.scan_fn_effects_expr(
                        &e.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                }
                Stmt::Send { msg, .. } => {
                    *has_sink = true;
                    self.scan_fn_effects_expr(
                        &msg.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                }
                Stmt::Leak(args) => {
                    *has_sink = true;
                    for a in args {
                        self.scan_fn_effects_expr(
                            &a.value.node,
                            scope,
                            params,
                            local_vars,
                            has_sink,
                            has_abort,
                            has_dynamic_call,
                            callees,
                        );
                    }
                }
                Stmt::Abort(_) => {
                    *has_abort = true;
                }
                Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                    *has_abort = true;
                    self.scan_fn_effects_expr(
                        &cond.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                }
                Stmt::Assign { pattern, value, .. } => {
                    self.scan_fn_effects_expr(
                        &value.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                    let mut bound = Vec::new();
                    collect_pattern_idents(pattern, &mut bound);
                    local_vars.extend(bound);
                }
                Stmt::Sample { pattern, dist } => {
                    self.scan_fn_effects_expr(
                        &dist.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                    let mut bound = Vec::new();
                    collect_pattern_idents(pattern, &mut bound);
                    local_vars.extend(bound);
                }
                Stmt::Recv {
                    pattern, source, ..
                } => {
                    self.scan_fn_effects_expr(
                        &source.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                    let mut bound = Vec::new();
                    collect_pattern_idents(pattern, &mut bound);
                    local_vars.extend(bound);
                }
                Stmt::Yield(value)
                | Stmt::StepRound { round: value }
                | Stmt::Expr(value) => {
                    self.scan_fn_effects_expr(
                        &value.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                }
                Stmt::Print(es) | Stmt::Log(es) => {
                    for e in es {
                        self.scan_fn_effects_expr(
                            &e.node,
                            scope,
                            params,
                            local_vars,
                            has_sink,
                            has_abort,
                            has_dynamic_call,
                            callees,
                        );
                    }
                }
                Stmt::Deliver { msg, .. } => {
                    self.scan_fn_effects_expr(
                        &msg.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                }
                Stmt::Plot { args } => {
                    for a in args {
                        self.scan_fn_effects_expr(
                            &a.value.node,
                            scope,
                            params,
                            local_vars,
                            has_sink,
                            has_abort,
                            has_dynamic_call,
                            callees,
                        );
                    }
                }
                Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                    self.scan_fn_effects_expr(
                        &e.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                }
                Stmt::For { var, iter, body } => {
                    self.scan_fn_effects_expr(
                        &iter.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                    let mut loop_locals = local_vars.clone();
                    let mut bound = Vec::new();
                    collect_pattern_idents(var, &mut bound);
                    loop_locals.extend(bound);
                    self.scan_fn_effects_stmts(
                        body,
                        scope,
                        params,
                        &mut loop_locals,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                }
                Stmt::While {
                    cond,
                    expected_iters,
                    body,
                } => {
                    self.scan_fn_effects_expr(
                        &cond.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                    if let Some(ei) = expected_iters {
                        self.scan_fn_effects_expr(
                            &ei.node,
                            scope,
                            params,
                            local_vars,
                            has_sink,
                            has_abort,
                            has_dynamic_call,
                            callees,
                        );
                    }
                    self.scan_fn_effects_stmts(
                        body,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                }
                Stmt::Loop { body } => {
                    self.scan_fn_effects_stmts(
                        body,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                }
                Stmt::If {
                    cond,
                    then_branch,
                    else_branch,
                } => {
                    self.scan_fn_effects_expr(
                        &cond.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                    self.scan_fn_effects_stmts(
                        then_branch,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                    if let Some(eb) = else_branch {
                        self.scan_fn_effects_stmts(
                            eb,
                            scope,
                            params,
                            local_vars,
                            has_sink,
                            has_abort,
                            has_dynamic_call,
                            callees,
                        );
                    }
                }
                Stmt::Match { scrutinee, arms } => {
                    self.scan_fn_effects_expr(
                        &scrutinee.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                    for (pat, arm_body) in arms {
                        let mut arm_locals = local_vars.clone();
                        let mut bound = Vec::new();
                        collect_pattern_idents(pat, &mut bound);
                        arm_locals.extend(bound);
                        self.scan_fn_effects_stmts(
                            arm_body,
                            scope,
                            params,
                            &mut arm_locals,
                            has_sink,
                            has_abort,
                            has_dynamic_call,
                            callees,
                        );
                    }
                }
                Stmt::Time { expr, iters, .. } => {
                    self.scan_fn_effects_expr(
                        &expr.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                    if let Some(it) = iters {
                        self.scan_fn_effects_expr(
                            &it.node,
                            scope,
                            params,
                            local_vars,
                            has_sink,
                            has_abort,
                            has_dynamic_call,
                            callees,
                        );
                    }
                }
                Stmt::BigO { target, vary } => {
                    self.scan_fn_effects_expr(
                        &target.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                    for (_, v) in vary {
                        self.scan_fn_effects_expr(
                            &v.node,
                            scope,
                            params,
                            local_vars,
                            has_sink,
                            has_abort,
                            has_dynamic_call,
                            callees,
                        );
                    }
                }
                Stmt::Return(None) | Stmt::Break(None) | Stmt::Continue => {}
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn scan_fn_effects_expr(
        &self,
        expr: &Expr,
        scope: &[String],
        params: &BTreeSet<String>,
        local_vars: &BTreeSet<String>,
        has_sink: &mut bool,
        has_abort: &mut bool,
        has_dynamic_call: &mut bool,
        callees: &mut Vec<String>,
    ) {
        match expr {
            Expr::Call {
                callee,
                using,
                args,
            } => {
                let empty = ScopeEnv::default();
                let resolved_fn = self.resolve_user_fn(&callee.node, &empty, scope);
                let mut callee_is_local = false;
                match &callee.node {
                    Expr::Ident(name) => {
                        if params.contains(name) || local_vars.contains(name) {
                            *has_dynamic_call = true;
                            callee_is_local = true;
                        }
                    }
                    Expr::Field { .. } => {
                        let raw = callee_path(&callee.node);
                        let raw_root = raw.split('.').next().unwrap_or(&raw);
                        let is_local_root = !raw.is_empty()
                            && (params.contains(raw_root) || local_vars.contains(raw_root));
                        callee_is_local = is_local_root;
                        let is_static_user_fn = !is_local_root && resolved_fn.is_some();
                        let is_trusted_ns = if raw.is_empty() || is_local_root {
                            false
                        } else {
                            let canon = self.canonicalize_path(&raw, &empty, scope);
                            canon.rsplit_once('.').is_some_and(|(owner, _)| {
                                self.is_trusted_qualified_owner(owner, &empty, scope)
                            })
                        };
                        if !is_static_user_fn && !is_trusted_ns {
                            *has_dynamic_call = true;
                        }
                    }
                    Expr::Lambda { .. }
                    | Expr::Index { .. }
                    | Expr::Call { .. }
                    | Expr::IfExpr { .. } => {
                        *has_dynamic_call = true;
                    }
                    _ => {}
                }
                if !callee_is_local {
                    if let Some(target) = resolved_fn {
                        callees.push(target);
                    }
                }
                self.scan_fn_effects_expr(
                    &callee.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
                for (_, u_expr) in using {
                    self.scan_fn_effects_expr(
                        &u_expr.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                }
                for a in args {
                    self.scan_fn_effects_expr(
                        &a.value.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                }
            }
            Expr::Unary { expr: inner, .. }
            | Expr::Card(inner)
            | Expr::Prob(inner)
            | Expr::InlineSample(inner) => {
                self.scan_fn_effects_expr(
                    &inner.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
            }
            Expr::Binary { lhs, rhs, .. } => {
                self.scan_fn_effects_expr(
                    &lhs.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
                self.scan_fn_effects_expr(
                    &rhs.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
            }
            Expr::Field { base, .. } => {
                self.scan_fn_effects_expr(
                    &base.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
            }
            Expr::Index { base, index } => {
                self.scan_fn_effects_expr(
                    &base.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
                self.scan_fn_effects_expr(
                    &index.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
            }
            Expr::Slice { base, start, end } => {
                self.scan_fn_effects_expr(
                    &base.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
                if let Some(s) = start {
                    self.scan_fn_effects_expr(
                        &s.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                }
                if let Some(e) = end {
                    self.scan_fn_effects_expr(
                        &e.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                }
            }
            Expr::Range { start, end, .. } => {
                self.scan_fn_effects_expr(
                    &start.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
                self.scan_fn_effects_expr(
                    &end.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
            }
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
                for x in xs {
                    self.scan_fn_effects_expr(
                        &x.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                }
            }
            Expr::Map(entries) => {
                for (k, v) in entries {
                    self.scan_fn_effects_expr(
                        &k.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                    self.scan_fn_effects_expr(
                        &v.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                }
            }
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                self.scan_fn_effects_expr(
                    &cond.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
                self.scan_fn_effects_expr(
                    &then_expr.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
                self.scan_fn_effects_expr(
                    &else_expr.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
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
                self.scan_fn_effects_expr(
                    &iter.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
                let mut comp_locals = local_vars.clone();
                let mut bound = Vec::new();
                collect_pattern_idents(var, &mut bound);
                comp_locals.extend(bound);
                self.scan_fn_effects_expr(
                    &elem.node,
                    scope,
                    params,
                    &comp_locals,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
                if let Some(f) = filter {
                    self.scan_fn_effects_expr(
                        &f.node,
                        scope,
                        params,
                        &comp_locals,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
                }
            }
            Expr::Lambda {
                params: lam_params,
                body,
            } => {
                let mut lam_locals = local_vars.clone();
                for p in lam_params {
                    lam_locals.insert(p.name.clone());
                }
                match body {
                    LambdaBody::Expr(e) => {
                        self.scan_fn_effects_expr(
                            &e.node,
                            scope,
                            params,
                            &lam_locals,
                            has_sink,
                            has_abort,
                            has_dynamic_call,
                            callees,
                        );
                    }
                    LambdaBody::Block(stmts) => {
                        self.scan_fn_effects_stmts(
                            stmts,
                            scope,
                            params,
                            &mut lam_locals,
                            has_sink,
                            has_abort,
                            has_dynamic_call,
                            callees,
                        );
                    }
                }
            }
            Expr::Realizes { proto, func } => {
                self.scan_fn_effects_expr(
                    &proto.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
                self.scan_fn_effects_expr(
                    &func.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
            }
            Expr::Indiff {
                construction,
                ideal,
                simulator,
            } => {
                self.scan_fn_effects_expr(
                    &construction.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
                self.scan_fn_effects_expr(
                    &ideal.node,
                    scope,
                    params,
                    local_vars,
                    has_sink,
                    has_abort,
                    has_dynamic_call,
                    callees,
                );
                if let Some(sim) = simulator {
                    self.scan_fn_effects_expr(
                        &sim.node,
                        scope,
                        params,
                        local_vars,
                        has_sink,
                        has_abort,
                        has_dynamic_call,
                        callees,
                    );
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

    fn alloc_mask_id(&mut self, var: &str, span: Span) -> String {
        if self.in_loop_fixpoint > 0 {
            format!("loop{}#{}@{}#{}", self.current_fixpoint_epoch, var, span.start, span.end)
        } else {
            let uid = self.next_mask_uid;
            self.next_mask_uid += 1;
            format!("m#{uid}:{var}")
        }
    }

    fn mark_param_metadata(&self, p: &Param, scope: &[String], env: &mut ScopeEnv) {
        if let Some(ty) = &p.ty {
            let mut v1 = BTreeSet::new();
            if self.is_group_type_resolved(ty, scope, &mut v1) {
                env.group_owners.insert(p.name.clone());
            }
            let mut v2 = BTreeSet::new();
            if self.is_generator_type_resolved(ty, scope, &mut v2) {
                env.group_generators.insert(p.name.clone());
                if let Some(existing) = env.labels.get_mut(&p.name) {
                    existing.is_verified_generator = true;
                }
            }
            let mut v3 = BTreeSet::new();
            if self.is_trusted_crypto_type_resolved(ty, scope, &mut v3) {
                env.trusted_crypto_owners.insert(p.name.clone());
            }
        }
    }

    fn commit_consumed_masks(&mut self, env: &mut ScopeEnv) {
        for mask in std::mem::take(&mut self.stmt_consumed_masks) {
            env.spent_masks.insert(mask);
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
        let scope = &self.module_stack;
        match expr {
            Expr::Ident(name) => {
                if env.group_owners.contains(name) {
                    return true;
                }
                if env.locally_bound.contains(name) {
                    return false;
                }
                if self.resolve_const_def(name, scope).is_some() {
                    return false;
                }
                let canon = self.canonicalize_path(name, env, scope);
                if self.is_declared_algebra(name) || self.is_declared_algebra(&canon) {
                    return true;
                }
                is_known_std_curve_name(&canon)
            }
            Expr::Field { .. } => {
                let raw = callee_path(expr);
                if raw.is_empty() {
                    return false;
                }
                let root = raw.split('.').next().unwrap_or(&raw);
                if env.locally_bound.contains(root) && !env.group_owners.contains(root) {
                    return false;
                }
                if self.resolve_const_def(&raw, scope).is_some()
                    || self.resolve_const_def(root, scope).is_some()
                {
                    return false;
                }
                let canon = self.canonicalize_path(&raw, env, scope);
                if self.is_declared_algebra(&raw) || self.is_declared_algebra(&canon) {
                    return true;
                }
                let canon_root = canon.split('.').next().unwrap_or(&canon);
                if canon_root == "std" && !env.locally_bound.contains("std") {
                    return true;
                }
                is_known_std_curve_name(&canon)
            }
            _ => false,
        }
    }

    fn is_verified_pow_generator(&self, expr: &Expr, env: &ScopeEnv) -> bool {
        let scope = &self.module_stack;
        match expr {
            Expr::Ident(name) => {
                if env.group_generators.contains(name)
                    || env.get(name).is_some_and(|v| v.is_verified_generator)
                {
                    return true;
                }
                if env.locally_bound.contains(name) {
                    return false;
                }
                if self.resolve_const_def(name, scope).is_some()
                    || self.lookup_import_alias(name, scope).is_some()
                {
                    return false;
                }
                let empty = ScopeEnv::default();
                if self.is_shadowed_by_user_def(expr, &empty, scope) {
                    return false;
                }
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
        let scope = &self.module_stack;
        match expr {
            Expr::Ident(name) => {
                if env.group_generators.contains(name)
                    || env.get(name).is_some_and(|v| v.is_verified_generator)
                {
                    return true;
                }
                if env.locally_bound.contains(name) {
                    return false;
                }
                if self.resolve_const_def(name, scope).is_some()
                    || self.lookup_import_alias(name, scope).is_some()
                {
                    return false;
                }
                let empty = ScopeEnv::default();
                if self.is_shadowed_by_user_def(expr, &empty, scope) {
                    return false;
                }
                // Preserve implicit curve generator `G` (e.g. `pk = G * sk`) when
                // unshadowed by locals, constants, imports, or user defs.
                name == "G"
            }
            Expr::Field { base, field } => {
                matches!(field.as_str(), "g" | "G") && self.is_group_owner_expr(&base.node, env)
            }
            _ => false,
        }
    }

    fn intern_closure(&mut self, def: ClosureDef) -> usize {
        if def.fixpoint_epoch > 0 {
            if let Some((idx, existing)) = self.closure_defs.iter_mut().enumerate().find(|(_, e)| {
                e.fixpoint_epoch == def.fixpoint_epoch
                    && e.module_scope == def.module_scope
                    && e.params == def.params
                    && e.body == def.body
            }) {
                merge_env(&mut existing.captured_env, &def.captured_env);
                return idx;
            }
        } else if let Some(idx) = self.closure_defs.iter().position(|e| {
            e.fixpoint_epoch == 0
                && e.module_scope == def.module_scope
                && e.params == def.params
                && e.body == def.body
                && e.captured_env == def.captured_env
        }) {
            return idx;
        }
        let id = self.closure_defs.len();
        self.closure_defs.push(def);
        id
    }

    fn is_trusted_crypto_init(&self, expr: &Expr, env: &ScopeEnv, scope: &[String]) -> (bool, bool) {
        match expr {
            Expr::Ident(name) => {
                if env.trusted_crypto_owners.contains(name) {
                    return (true, env.pk_crypto_owners.contains(name));
                }
                if env.locally_bound.contains(name) {
                    return (false, false);
                }
                if self.is_shadowed_by_user_def(expr, env, scope) {
                    return (false, false);
                }
                let canon = self.canonicalize_path(name, env, scope);
                let trusted =
                    self.is_imported_std_name(name, scope) || is_canonical_crypto_namespace(&canon);
                let pk = is_pk_crypto_namespace(&canon);
                (trusted, pk)
            }
            Expr::Field { .. } => {
                let raw = callee_path(expr);
                if raw.is_empty() {
                    return (false, false);
                }
                let canon = self.canonicalize_path(&raw, env, scope);
                let trusted = self.is_trusted_qualified_owner(&canon, env, scope);
                let pk = is_pk_crypto_namespace(&canon);
                (trusted, pk)
            }
            Expr::Call { callee, .. } => {
                if self.is_shadowed_by_user_def(&callee.node, env, scope) {
                    return (false, false);
                }
                let raw = callee_path(&callee.node);
                if raw.is_empty() {
                    return (false, false);
                }
                let root = raw.split('.').next().unwrap_or(&raw);
                if env.locally_bound.contains(root) && !env.trusted_crypto_owners.contains(root) {
                    return (false, false);
                }
                let canon = self.canonicalize_path(&raw, env, scope);
                let (owner, tail) = match canon.rsplit_once('.') {
                    Some((o, t)) => (Some(o), t),
                    None => (None, canon.as_str()),
                };
                match owner {
                    Some(o) => (
                        self.is_trusted_qualified_owner(o, env, scope),
                        is_pk_crypto_namespace(o) || is_pk_crypto_namespace(&canon),
                    ),
                    None => {
                        let trusted = !env.locally_bound.contains(tail)
                            && (self.is_imported_std_name(tail, scope)
                                || is_canonical_crypto_namespace(tail));
                        (trusted, is_pk_crypto_namespace(tail))
                    }
                }
            }
            _ => (false, false),
        }
    }

    fn is_trusted_qualified_owner(&self, owner: &str, env: &ScopeEnv, scope: &[String]) -> bool {
        let canon = self.canonicalize_path(owner, env, scope);
        let root = canon.split('.').next().unwrap_or(&canon);
        if env.locally_bound.contains(root) {
            return env.trusted_crypto_owners.contains(root);
        }
        if root == "std" {
            return true;
        }
        if let Some(raw_root) = owner.split('.').next() {
            if env.locally_bound.contains(raw_root) && !env.trusted_crypto_owners.contains(raw_root)
            {
                return false;
            }
        }
        if self.is_user_defined_type_or_scheme(&canon, scope) {
            return false;
        }
        self.is_imported_std_name(&canon, scope)
            || is_canonical_crypto_namespace(&canon)
            || classify_stdlib_owner(&canon) != PrimitiveRole::Unknown
    }

    fn is_effective_declassify_callee(&self, callee: &Expr, env: &ScopeEnv, scope: &[String]) -> bool {
        // Builtin `declassify` is strictly unshadowed, case-sensitive bare `Ident("declassify")`.
        let Expr::Ident(name) = callee else {
            return false;
        };
        if name != "declassify" {
            return false;
        }
        if env.locally_bound.contains(name) || env.closures.contains_key(name) {
            return false;
        }
        if self.lookup_import_alias(name, scope).is_some() {
            return false;
        }
        if self.resolve_const_def(name, scope).is_some() {
            return false;
        }
        if self.is_shadowed_by_user_def(callee, env, scope) {
            return false;
        }
        true
    }

    fn is_effective_declassify_call(&self, expr: &Expr, env: &ScopeEnv, scope: &[String]) -> bool {
        matches!(expr, Expr::Call { callee, .. } if self.is_effective_declassify_callee(&callee.node, env, scope))
    }

    fn collect_declassified_idents(
        &self,
        expr: &Expr,
        env: &ScopeEnv,
        scope: &[String],
    ) -> Vec<String> {
        let mut out = Vec::new();
        if let Expr::Call { callee, args, .. } = expr {
            if self.is_effective_declassify_callee(&callee.node, env, scope) {
                for a in args {
                    if let Expr::Ident(id) = &a.value.node {
                        out.push(id.clone());
                    }
                }
            }
        }
        out
    }

    fn is_effective_hiding_callee(&self, callee: &Expr, env: &ScopeEnv, scope: &[String]) -> bool {
        let raw = callee_path(callee);
        if raw.is_empty() {
            return false;
        }
        let raw_root = raw.split('.').next().unwrap_or(&raw);
        if env.locally_bound.contains(raw_root) && !env.trusted_crypto_owners.contains(raw_root) {
            return false;
        }
        if let Expr::Ident(name) = callee {
            if env.closures.contains_key(name) || env.locally_bound.contains(name) {
                return false;
            }
        }
        if self.is_shadowed_by_user_def(callee, env, scope) {
            return false;
        }
        let canon = self.canonicalize_path(&raw, env, scope);
        if is_scheme_hiding_path(&canon, &self.schemes, scope) {
            return true;
        }
        if let Some((owner, tail)) = canon.rsplit_once('.') {
            if !self.is_trusted_qualified_owner(owner, env, scope) {
                return false;
            }
            let is_pk_owner =
                is_pk_crypto_namespace(owner) || env.pk_crypto_owners.contains(raw_root);
            let tail_lc = tail.to_ascii_lowercase();
            if is_pk_owner
                && matches!(
                    tail_lc.as_str(),
                    "encrypt"
                        | "encrypt_batch"
                        | "enc"
                        | "partial_dec_with_proof"
                        | "combine_dlog_small"
                        | "rerand_mul"
                        | "hom_add"
                )
            {
                return true;
            }
        }
        is_hiding_path_name(&canon, &self.schemes)
    }

    fn is_effective_xor_bytes_callee(&self, callee: &Expr, env: &ScopeEnv, scope: &[String]) -> bool {
        let raw = callee_path(callee);
        if raw.is_empty() {
            return false;
        }
        let raw_root = raw.split('.').next().unwrap_or(&raw);
        if env.locally_bound.contains(raw_root) && !env.trusted_crypto_owners.contains(raw_root) {
            return false;
        }
        if self.is_shadowed_by_user_def(callee, env, scope) {
            return false;
        }
        let canon = self.canonicalize_path(&raw, env, scope);
        if let Some((owner, _)) = canon.rsplit_once('.') {
            if !self.is_trusted_qualified_owner(owner, env, scope) {
                return false;
            }
        }
        canon.rsplit('.').next().unwrap_or(&canon) == "xor_bytes"
    }

    fn resolve_user_fn(&self, callee: &Expr, env: &ScopeEnv, scope: &[String]) -> Option<String> {
        let raw = callee_path(callee);
        if raw.is_empty() {
            return None;
        }
        let raw_root = raw.split('.').next().unwrap_or(&raw);
        if env.locally_bound.contains(raw_root) {
            return None;
        }
        // 1. Canonicalize import aliases first so `import Evil as MyEnc` always
        //    takes precedence over an unaliased scheme/fn named `MyEnc` (even when
        //    the aliased target is missing/unseen, never fall through to `raw`).
        let canon = self.canonicalize_path(&raw, env, scope);
        if canon != raw {
            return self.resolve_user_fn_by_path(&canon, scope);
        }
        // 2. Try raw path in enclosing module scopes.
        self.resolve_user_fn_by_path(&raw, scope)
    }

    fn resolve_user_fn_by_path(&self, path: &str, scope: &[String]) -> Option<String> {
        for depth in (0..=scope.len()).rev() {
            let candidate = if depth == 0 {
                path.to_string()
            } else {
                format!("{}.{path}", scope[..depth].join("."))
            };
            if self.user_fns.contains_key(&candidate) {
                return Some(candidate);
            }
        }
        if self.user_fns.contains_key(path) {
            return Some(path.to_string());
        }
        None
    }

    fn is_shadowed_by_user_def(&self, callee: &Expr, env: &ScopeEnv, scope: &[String]) -> bool {
        if self.resolve_user_fn(callee, env, scope).is_some() {
            return true;
        }
        let raw = callee_path(callee);
        if raw.is_empty() {
            return false;
        }
        let canon = self.canonicalize_path(&raw, env, scope);
        for path in [raw.as_str(), canon.as_str()] {
            if self.user_fns.contains_key(path) {
                return true;
            }
            let target = path.rsplit_once('.').map_or(path, |(owner, _)| owner);
            for depth in (0..=scope.len()).rev() {
                let candidate = if depth == 0 {
                    target.to_string()
                } else {
                    format!("{}.{target}", scope[..depth].join("."))
                };
                if self.user_fns.contains_key(&candidate)
                    || self.user_schemes.contains(&candidate)
                {
                    return true;
                }
            }
            if self.user_scheme_short_names.contains(target) {
                return true;
            }
            if let Some(first) = path.split('.').next() {
                if first != target {
                    for depth in (0..=scope.len()).rev() {
                        let candidate = if depth == 0 {
                            first.to_string()
                        } else {
                            format!("{}.{first}", scope[..depth].join("."))
                        };
                        if self.user_schemes.contains(&candidate) {
                            return true;
                        }
                    }
                    if self.user_scheme_short_names.contains(first) {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Verifies that a hiding builtin call genuinely hides its message (e.g.
    /// symmetric ciphers require a secret, non-constant, non-zero key; PKE
    /// requires a non-constant, non-zero public key; invalid arities/named args
    /// fail closed).
    fn hiding_call_actually_hides(
        &self,
        callee: &Expr,
        args: &[CallArg],
        arg_vals: &[FlowVal],
        env: &ScopeEnv,
        scope: &[String],
    ) -> bool {
        let raw = callee_path(callee);
        let canon = self.canonicalize_path(&raw, env, scope);
        let tail_lc = canon
            .rsplit('.')
            .next()
            .unwrap_or(&canon)
            .to_ascii_lowercase();
        let owner_opt = canon.rsplit_once('.').map(|(o, _)| o);
        let raw_root = raw.split('.').next().unwrap_or(&raw);
        let is_pk_owner = owner_opt.is_some_and(is_pk_crypto_namespace)
            || env.pk_crypto_owners.contains(raw_root);

        // 0. Declared scheme methods on canonical (non-aliased) paths — checked first
        //    so `@roles(...)` and `is_aead` metadata govern both positional and named args
        //    (e.g. `FooBar.enc(m = secret, k = key)` for `AEAD`/`SymEnc`, `ToyKEM.encapsulate(pk)`).
        if let Some((Some(owner), method)) = split_path_owner(&canon) {
            if let Some(info) = lookup_scheme_info_scoped(&self.schemes, &owner, scope) {
                let role = canonical_method_role(&method);
                let prim_role = scheme_info_to_role(info);
                let schema_callee = format!("{}.{method}", info.qualified_name);
                let schema = resolve_call_schema(&schema_callee, args.len(), &self.schemes);
                return match (prim_role, role) {
                    (PrimitiveRole::Aead | PrimitiveRole::SymEnc, Some("encrypt"))
                    | (PrimitiveRole::Mac, Some("tag")) => {
                        if args.len() < 2 {
                            return false;
                        }
                        let Some((key_expr, kv)) = resolve_declared_key_arg(
                            info,
                            &method,
                            role,
                            schema.key_idx,
                            0,
                            args,
                            arg_vals,
                        ) else {
                            return false;
                        };
                        if is_literal_expr(key_expr) || is_zero_expr_in_env(key_expr, env) {
                            return false;
                        }
                        !kv.is_known_zero && !kv.is_known_constant && kv.label() == Label::Secret
                    }
                    (PrimitiveRole::Pke, Some("encrypt"))
                    | (PrimitiveRole::Kem, Some("encapsulate")) => {
                        if args.is_empty() {
                            return false;
                        }
                        let Some((key_expr, kv)) = resolve_declared_key_arg(
                            info,
                            &method,
                            role,
                            schema.key_idx,
                            0,
                            args,
                            arg_vals,
                        ) else {
                            return false;
                        };
                        if is_literal_expr(key_expr) || is_zero_expr_in_env(key_expr, env) {
                            return false;
                        }
                        !kv.is_known_zero && !kv.is_known_constant
                    }
                    (PrimitiveRole::Signature, Some("sign")) => {
                        if args.len() < 2 {
                            return false;
                        }
                        let Some((sk_expr, sk_val)) = resolve_declared_key_arg(
                            info,
                            &method,
                            role,
                            schema.key_idx,
                            0,
                            args,
                            arg_vals,
                        ) else {
                            return false;
                        };
                        if is_literal_expr(sk_expr)
                            || is_zero_expr_in_env(sk_expr, env)
                            || sk_val.is_known_zero
                            || sk_val.is_known_constant
                            || sk_val.label() != Label::Secret
                        {
                            return false;
                        }
                        // Signatures authenticate messages; they do not hide secret messages.
                        let msg_idx = schema.msg_idx.unwrap_or(1);
                        let key_param_name = schema.key_idx.and_then(|ki| {
                            find_scheme_method_info(info, &method, role)
                                .and_then(|m| m.params.get(ki))
                                .map(|p| p.name.as_str())
                        });
                        if args.iter().any(|a| a.name.is_some()) {
                            let Some((_, msg_val)) = resolve_declared_msg_arg(
                                info,
                                &method,
                                role,
                                schema.msg_idx,
                                1,
                                args,
                                arg_vals,
                            ) else {
                                return false;
                            };
                            if msg_val.label() == Label::Secret {
                                return false;
                            }
                            let key_idx = schema.key_idx.unwrap_or(0);
                            args.iter().enumerate().all(|(i, a)| {
                                let is_key = match (a.name.as_deref(), key_param_name) {
                                    (Some(an), Some(kn)) => an == kn,
                                    (Some(_), None) => false,
                                    (None, _) => i == key_idx,
                                };
                                is_key || arg_vals.get(i).is_some_and(|v| v.label() != Label::Secret)
                            })
                        } else {
                            let Some(msg_val) = arg_vals.get(msg_idx) else {
                                return false;
                            };
                            let key_idx = schema.key_idx.unwrap_or(0);
                            msg_val.label() != Label::Secret
                                && arg_vals.iter().enumerate().all(|(i, v)| {
                                    i == key_idx || v.label() != Label::Secret
                                })
                        }
                    }
                    (PrimitiveRole::Hash, Some("hash")) => !args.is_empty(),
                    (PrimitiveRole::Unknown, Some("commit"))
                        if info.effective_kind == Some(SchemeKind::Commitment) =>
                    {
                        !args.is_empty()
                    }
                    _ => false,
                };
            }
        }

        // 1. Canonical primitive schema validation (fail closed on any schema error).
        let resolved = match resolve_call_args_aead_flex(&canon, args) {
            Ok(resolved) => resolved,
            Err(_) => return false,
        };
        if matches!(tail_lc.as_str(), "sign" | "ds_sign") {
            let [sk_expr, msg_expr] = resolved.as_slice() else {
                return false;
            };
            if is_literal_expr(sk_expr) || is_zero_expr_in_env(sk_expr, env) {
                return false;
            }
            let Some(sk_val) = arg_idx_for_expr(args, sk_expr).and_then(|ai| arg_vals.get(ai))
            else {
                return false;
            };
            if sk_val.is_known_zero
                || sk_val.is_known_constant
                || sk_val.label() != Label::Secret
            {
                return false;
            }
            // Signatures authenticate messages; they do not hide secret messages.
            let Some(msg_val) = arg_idx_for_expr(args, msg_expr).and_then(|ai| arg_vals.get(ai))
            else {
                return false;
            };
            return msg_val.label() != Label::Secret;
        }
        if let Some(key_indices) = hiding_key_arg_indices(&canon, resolved.len()) {
            let is_pke = matches!(tail_lc.as_str(), "pke_enc" | "aenc") || is_pk_owner;
            for &idx in key_indices {
                let Some(key_expr) = resolved.get(idx) else {
                    return false;
                };
                let key_val = arg_idx_for_expr(args, key_expr).and_then(|ai| arg_vals.get(ai));
                if is_literal_expr(key_expr) || is_zero_expr_in_env(key_expr, env) {
                    return false;
                }
                if let Some(kv) = key_val {
                    if kv.is_known_zero || kv.is_known_constant {
                        return false;
                    }
                    if !is_pke && kv.label() != Label::Secret {
                        return false;
                    }
                } else if !is_pke {
                    return false;
                }
            }
            return true;
        }

        // 2. Exact public-key namespace encryption calls (e.g. `PKE.encrypt_batch`).
        if is_pk_owner && matches!(tail_lc.as_str(), "encrypt" | "encrypt_batch" | "enc") {
            if args.is_empty() {
                return false;
            }
            let named_key_indices: Vec<usize> = args
                .iter()
                .enumerate()
                .filter_map(|(i, a)| {
                    let n = a.name.as_deref()?;
                    matches!(n.to_ascii_lowercase().as_str(), "pk" | "pubkey" | "key")
                        .then_some(i)
                })
                .collect();
            let ki = if !named_key_indices.is_empty() {
                if named_key_indices.len() != 1 {
                    return false;
                }
                named_key_indices[0]
            } else if args[0].name.is_none() {
                0
            } else {
                return false;
            };
            let key_expr = &args[ki].value.node;
            if is_literal_expr(key_expr) || is_zero_expr_in_env(key_expr, env) {
                return false;
            }
            let Some(kv) = arg_vals.get(ki) else {
                return false;
            };
            if kv.is_known_zero || kv.is_known_constant {
                return false;
            }
            return true;
        }

        // 2a. Exact threshold/homomorphic operations on verified PK namespaces (e.g. `ElGamal.ThresholdExp`).
        if is_pk_owner
            && matches!(
                tail_lc.as_str(),
                "partial_dec_with_proof" | "combine_dlog_small" | "rerand_mul" | "hom_add"
            )
        {
            return !args.is_empty();
        }

        // 2b. Exact `aead_seal` keyed symmetric primitive compatibility
        // (`w5_infoflow_tests.rs:941`; not yet listed in `call_schema.rs`).
        if tail_lc == "aead_seal" {
            if !(2..=4).contains(&args.len()) || args.iter().any(|a| a.name.is_some()) {
                return false;
            }
            let key_expr = &args[0].value.node;
            if is_literal_expr(key_expr) || is_zero_expr_in_env(key_expr, env) {
                return false;
            }
            let Some(kv) = arg_vals.first() else {
                return false;
            };
            return !kv.is_known_zero && !kv.is_known_constant && kv.label() == Label::Secret;
        }

        // 3. Explicit exact unkeyed-hiding allowlist.
        if is_unkeyed_hiding_name(&tail_lc) {
            return !args.is_empty();
        }

        // 4. Everything else fails closed.
        false
    }

    // -----------------------------------------------------------------------
    // Entry Traversal
    // -----------------------------------------------------------------------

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
                    let mut visited_fns = BTreeSet::new();
                    self.collect_secret_params_in_proto(
                        body,
                        &param_names,
                        &scope,
                        &mut structural_secrets,
                        &mut visited_fns,
                    );
                    let prev_pub_coins = std::mem::take(&mut self.published_public_coins);
                    collect_published_public_coins_in_proto(
                        body,
                        None,
                        &mut self.published_public_coins,
                    );
                    for p in params {
                        let mut fvis = BTreeSet::new();
                        let type_is_secret = p
                            .ty
                            .as_ref()
                            .is_some_and(|t| self.is_secret_type_resolved(t, &scope, &mut fvis));
                        let force_secret = has_secret_param_attr(attrs, &p.name)
                            || structural_secrets.contains(&p.name)
                            || is_secret_name(&p.name);
                        let val = if let Some(ty) = &p.ty {
                            let mut fv_vis = BTreeSet::new();
                            let typed_val = self.flow_val_for_type(ty, &p.name, &scope, &mut fv_vis);
                            if force_secret && typed_val.label() != Label::Secret {
                                self.secret_vars.insert(p.name.clone());
                                FlowVal::secret(Some(p.name.clone()))
                            } else {
                                if type_is_secret || typed_val.label() == Label::Secret {
                                    self.secret_vars.insert(p.name.clone());
                                }
                                typed_val
                            }
                        } else if force_secret {
                            self.secret_vars.insert(p.name.clone());
                            FlowVal::secret(Some(p.name.clone()))
                        } else {
                            FlowVal::public()
                        };
                        env.set_overwrite(&p.name, val);
                        self.mark_param_metadata(p, &scope, &mut env);
                    }
                    let prev_proto = self.active_protocol.replace(name.clone());
                    let prev_consumed = std::mem::take(&mut self.stmt_consumed_masks);
                    let prev_term = self.call_term_pc.take();
                    self.visit_proto_stmts(name, body, &mut env, PcState::PUBLIC);
                    self.call_term_pc = prev_term;
                    self.stmt_consumed_masks = prev_consumed;
                    self.active_protocol = prev_proto;
                    self.published_public_coins = prev_pub_coins;
                }
                TopDecl::ZkTx {
                    name,
                    public_params,
                    private_params,
                    state,
                    requires,
                    ..
                } => {
                    let scope = self.module_stack.clone();
                    let mut env = ScopeEnv::default();
                    for p in public_params {
                        let val = if let Some(ty) = &p.ty {
                            let mut fv_vis = BTreeSet::new();
                            self.flow_val_for_type(ty, &p.name, &scope, &mut fv_vis)
                        } else {
                            FlowVal::public()
                        };
                        if val.label() == Label::Secret {
                            self.secret_vars.insert(p.name.clone());
                        }
                        env.set_overwrite(&p.name, val);
                        self.mark_param_metadata(p, &scope, &mut env);
                    }
                    for p in private_params {
                        env.set_overwrite(&p.name, FlowVal::secret(Some(p.name.clone())));
                        self.mark_param_metadata(p, &scope, &mut env);
                        self.secret_vars.insert(p.name.clone());
                    }
                    let prev_proto = self.active_protocol.replace(name.clone());
                    let prev_consumed = std::mem::take(&mut self.stmt_consumed_masks);
                    let prev_term = self.call_term_pc.take();
                    for (k, v) in state {
                        let prev_span = self.current_span;
                        self.current_span = pick_span(v.span, prev_span);
                        let val = self.eval_expr_val(&v.node, &env, PcState::PUBLIC);
                        self.current_span = prev_span;
                        self.commit_consumed_masks(&mut env);
                        if val.label() == Label::Secret {
                            self.secret_vars.insert(k.clone());
                        }
                        let mut stored = val;
                        if is_zero_expr(&v.node) {
                            stored.is_known_zero = true;
                        }
                        env.set_overwrite(k, stored);
                    }
                    self.visit_stmts(name, None, requires, &mut env, PcState::PUBLIC);
                    self.call_term_pc = prev_term;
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
                    // When a file declares at least one protocol, scheme, game, theorem,
                    // or zk_tx, skip uncalled standalone `fn` definitions (reachable ones
                    // are analyzed context-sensitively from their entry points).
                    if self.has_non_fn_entry_decl {
                        continue;
                    }
                    let scope = self.module_stack.clone();
                    let mut env = ScopeEnv::default();
                    for p in params {
                        let mut fvis = BTreeSet::new();
                        let type_is_secret = p
                            .ty
                            .as_ref()
                            .is_some_and(|t| self.is_secret_type_resolved(t, &scope, &mut fvis));
                        let force_secret = has_secret_param_attr(attrs, &p.name)
                            || is_secret_name(&p.name);
                        let val = if let Some(ty) = &p.ty {
                            let mut fv_vis = BTreeSet::new();
                            let typed_val = self.flow_val_for_type(ty, &p.name, &scope, &mut fv_vis);
                            if force_secret && typed_val.label() != Label::Secret {
                                self.secret_vars.insert(p.name.clone());
                                FlowVal::secret(Some(p.name.clone()))
                            } else {
                                if type_is_secret || typed_val.label() == Label::Secret {
                                    self.secret_vars.insert(p.name.clone());
                                }
                                typed_val
                            }
                        } else if force_secret {
                            self.secret_vars.insert(p.name.clone());
                            FlowVal::secret(Some(p.name.clone()))
                        } else {
                            FlowVal::public()
                        };
                        env.set_overwrite(&p.name, val);
                        self.mark_param_metadata(p, &scope, &mut env);
                    }
                    let prev_proto = self.active_protocol.replace(name.clone());
                    let prev_consumed = std::mem::take(&mut self.stmt_consumed_masks);
                    let prev_term = self.call_term_pc.take();
                    self.visit_stmts(name, None, body, &mut env, PcState::PUBLIC);
                    self.call_term_pc = prev_term;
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
        visited_fns: &mut BTreeSet<String>,
    ) {
        if params.is_empty() {
            return;
        }
        for ps in stmts {
            match &ps.node {
                ProtoStmt::State(entries) => {
                    for (_, v) in entries {
                        self.collect_secret_params_in_expr(
                            &v.node,
                            params,
                            scope,
                            out,
                            visited_fns,
                        );
                    }
                }
                ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                    self.collect_secret_params_in_proto(body, params, scope, out, visited_fns);
                }
                ProtoStmt::LoopRound { range, body, .. } => {
                    self.collect_secret_params_in_expr(
                        &range.node,
                        params,
                        scope,
                        out,
                        visited_fns,
                    );
                    self.collect_secret_params_in_proto(body, params, scope, out, visited_fns);
                }
                ProtoStmt::PartyBlock { body, .. } => {
                    self.collect_secret_params_in_stmts(body, params, scope, out, visited_fns);
                }
                ProtoStmt::SendArrow { msg, .. } => {
                    self.collect_secret_params_in_expr(
                        &msg.node,
                        params,
                        scope,
                        out,
                        visited_fns,
                    );
                }
                ProtoStmt::OnHandler {
                    args, guard, body, ..
                } => {
                    for a in args {
                        self.collect_secret_params_in_expr(
                            &a.node,
                            params,
                            scope,
                            out,
                            visited_fns,
                        );
                    }
                    if let Some(g) = guard {
                        self.collect_secret_params_in_expr(
                            &g.node,
                            params,
                            scope,
                            out,
                            visited_fns,
                        );
                    }
                    self.collect_secret_params_in_stmts(body, params, scope, out, visited_fns);
                }
                ProtoStmt::Stmt(s) => {
                    self.collect_secret_params_in_stmt(s, params, scope, out, visited_fns);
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
        visited_fns: &mut BTreeSet<String>,
    ) {
        for s in stmts {
            self.collect_secret_params_in_stmt(&s.node, params, scope, out, visited_fns);
        }
    }

    fn collect_secret_params_in_stmt(
        &self,
        stmt: &Stmt,
        params: &BTreeSet<String>,
        scope: &[String],
        out: &mut BTreeSet<String>,
        visited_fns: &mut BTreeSet<String>,
    ) {
        match stmt {
            Stmt::Assign { value, .. }
            | Stmt::Sample { dist: value, .. }
            | Stmt::Recv { source: value, .. }
            | Stmt::Output(value)
            | Stmt::Yield(value)
            | Stmt::StepRound { round: value }
            | Stmt::Expr(value) => {
                self.collect_secret_params_in_expr(&value.node, params, scope, out, visited_fns);
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                self.collect_secret_params_in_expr(&cond.node, params, scope, out, visited_fns);
            }
            Stmt::Print(es) | Stmt::Log(es) => {
                for e in es {
                    self.collect_secret_params_in_expr(&e.node, params, scope, out, visited_fns);
                }
            }
            Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
                self.collect_secret_params_in_expr(&msg.node, params, scope, out, visited_fns);
            }
            Stmt::Leak(args) | Stmt::Plot { args } => {
                for a in args {
                    self.collect_secret_params_in_expr(
                        &a.value.node,
                        params,
                        scope,
                        out,
                        visited_fns,
                    );
                }
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                self.collect_secret_params_in_expr(&e.node, params, scope, out, visited_fns);
            }
            Stmt::For { iter, body, .. } => {
                self.collect_secret_params_in_expr(&iter.node, params, scope, out, visited_fns);
                self.collect_secret_params_in_stmts(body, params, scope, out, visited_fns);
            }
            Stmt::While {
                cond,
                expected_iters,
                body,
            } => {
                self.collect_secret_params_in_expr(&cond.node, params, scope, out, visited_fns);
                if let Some(ei) = expected_iters {
                    self.collect_secret_params_in_expr(&ei.node, params, scope, out, visited_fns);
                }
                self.collect_secret_params_in_stmts(body, params, scope, out, visited_fns);
            }
            Stmt::Loop { body } => {
                self.collect_secret_params_in_stmts(body, params, scope, out, visited_fns);
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.collect_secret_params_in_expr(&cond.node, params, scope, out, visited_fns);
                self.collect_secret_params_in_stmts(then_branch, params, scope, out, visited_fns);
                if let Some(eb) = else_branch {
                    self.collect_secret_params_in_stmts(eb, params, scope, out, visited_fns);
                }
            }
            Stmt::Match { scrutinee, arms } => {
                self.collect_secret_params_in_expr(
                    &scrutinee.node,
                    params,
                    scope,
                    out,
                    visited_fns,
                );
                for (_, arm_body) in arms {
                    self.collect_secret_params_in_stmts(arm_body, params, scope, out, visited_fns);
                }
            }
            Stmt::Time { expr, iters, .. } => {
                self.collect_secret_params_in_expr(&expr.node, params, scope, out, visited_fns);
                if let Some(it) = iters {
                    self.collect_secret_params_in_expr(&it.node, params, scope, out, visited_fns);
                }
            }
            Stmt::BigO { target, vary } => {
                self.collect_secret_params_in_expr(&target.node, params, scope, out, visited_fns);
                for (_, v) in vary {
                    self.collect_secret_params_in_expr(&v.node, params, scope, out, visited_fns);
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
        visited_fns: &mut BTreeSet<String>,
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
                self.collect_secret_params_in_expr(&lhs.node, params, scope, out, visited_fns);
                self.collect_secret_params_in_expr(&rhs.node, params, scope, out, visited_fns);
            }
            Expr::Call {
                callee,
                using,
                args,
            } => {
                self.mark_call_secret_arg_params(
                    &callee.node,
                    args,
                    params,
                    scope,
                    out,
                    visited_fns,
                );
                self.collect_secret_params_in_expr(&callee.node, params, scope, out, visited_fns);
                for (_, u_expr) in using {
                    self.collect_secret_params_in_expr(
                        &u_expr.node,
                        params,
                        scope,
                        out,
                        visited_fns,
                    );
                }
                for a in args {
                    self.collect_secret_params_in_expr(
                        &a.value.node,
                        params,
                        scope,
                        out,
                        visited_fns,
                    );
                }
            }
            Expr::Unary { expr: inner, .. }
            | Expr::Card(inner)
            | Expr::Prob(inner)
            | Expr::InlineSample(inner) => {
                self.collect_secret_params_in_expr(&inner.node, params, scope, out, visited_fns);
            }
            Expr::Field { base, .. } => {
                self.collect_secret_params_in_expr(&base.node, params, scope, out, visited_fns);
            }
            Expr::Index { base, index } => {
                self.collect_secret_params_in_expr(&base.node, params, scope, out, visited_fns);
                self.collect_secret_params_in_expr(&index.node, params, scope, out, visited_fns);
            }
            Expr::Slice { base, start, end } => {
                self.collect_secret_params_in_expr(&base.node, params, scope, out, visited_fns);
                if let Some(s) = start {
                    self.collect_secret_params_in_expr(&s.node, params, scope, out, visited_fns);
                }
                if let Some(e) = end {
                    self.collect_secret_params_in_expr(&e.node, params, scope, out, visited_fns);
                }
            }
            Expr::Range { start, end, .. } => {
                self.collect_secret_params_in_expr(&start.node, params, scope, out, visited_fns);
                self.collect_secret_params_in_expr(&end.node, params, scope, out, visited_fns);
            }
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
                for x in xs {
                    self.collect_secret_params_in_expr(&x.node, params, scope, out, visited_fns);
                }
            }
            Expr::Map(entries) => {
                for (k, v) in entries {
                    self.collect_secret_params_in_expr(&k.node, params, scope, out, visited_fns);
                    self.collect_secret_params_in_expr(&v.node, params, scope, out, visited_fns);
                }
            }
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                self.collect_secret_params_in_expr(&cond.node, params, scope, out, visited_fns);
                self.collect_secret_params_in_expr(
                    &then_expr.node,
                    params,
                    scope,
                    out,
                    visited_fns,
                );
                self.collect_secret_params_in_expr(
                    &else_expr.node,
                    params,
                    scope,
                    out,
                    visited_fns,
                );
            }
            Expr::ListComp {
                elem, iter, filter, ..
            }
            | Expr::SetComp {
                elem, iter, filter, ..
            } => {
                self.collect_secret_params_in_expr(&elem.node, params, scope, out, visited_fns);
                self.collect_secret_params_in_expr(&iter.node, params, scope, out, visited_fns);
                if let Some(f) = filter {
                    self.collect_secret_params_in_expr(&f.node, params, scope, out, visited_fns);
                }
            }
            Expr::Lambda { body, .. } => match body {
                LambdaBody::Expr(e) => {
                    self.collect_secret_params_in_expr(&e.node, params, scope, out, visited_fns);
                }
                LambdaBody::Block(stmts) => {
                    self.collect_secret_params_in_stmts(stmts, params, scope, out, visited_fns);
                }
            },
            Expr::Realizes { proto, func } => {
                self.collect_secret_params_in_expr(&proto.node, params, scope, out, visited_fns);
                self.collect_secret_params_in_expr(&func.node, params, scope, out, visited_fns);
            }
            Expr::Indiff {
                construction,
                ideal,
                simulator,
            } => {
                self.collect_secret_params_in_expr(
                    &construction.node,
                    params,
                    scope,
                    out,
                    visited_fns,
                );
                self.collect_secret_params_in_expr(&ideal.node, params, scope, out, visited_fns);
                if let Some(sim) = simulator {
                    self.collect_secret_params_in_expr(&sim.node, params, scope, out, visited_fns);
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
        visited_fns: &mut BTreeSet<String>,
    ) {
        // Explicit named secret/key arguments always mark referenced parameters.
        for a in args {
            if let Some(name) = &a.name {
                if is_secret_kwarg_name(name) {
                    collect_param_idents(&a.value.node, params, out);
                }
            }
        }

        let empty = ScopeEnv::default();
        let raw_path = callee_path(callee);
        let canon_path = self.canonicalize_path(&raw_path, &empty, scope);

        // Interprocedural structural inference into user-defined functions.
        if let Some(fn_key) = self.resolve_user_fn(callee, &empty, scope) {
            if visited_fns.insert(fn_key.clone()) {
                if let Some(def) = self.user_fns.get(&fn_key).cloned() {
                    let callee_params: BTreeSet<String> =
                        def.params.iter().map(|p| p.name.clone()).collect();
                    let mut callee_secret_params = BTreeSet::new();
                    self.collect_secret_params_in_stmts(
                        &def.body,
                        &callee_params,
                        &def.module_scope,
                        &mut callee_secret_params,
                        visited_fns,
                    );
                    for (idx, p) in def.params.iter().enumerate() {
                        if callee_secret_params.contains(&p.name) {
                            if let Some(arg) = find_call_arg_for_param(args, idx, &p.name) {
                                collect_param_idents(&arg.value.node, params, out);
                            }
                        }
                    }
                }
                visited_fns.remove(&fn_key);
            }
            // Do not stop before checking SchemeKind metadata (e.g. spoofed `FakeEnc is SymEnc`).
        }

        // Positional secret slots keyed on SchemeInfo / `@roles` (even for spoofed
        // schemes like `FakeEnc is SymEnc`, whose key slot is still declared secret).
        if let Some((Some(owner), method)) = split_path_owner(&canon_path)
            .or_else(|| split_path_owner(&raw_path))
        {
            if let Some(info) = lookup_scheme_info_scoped(&self.schemes, &owner, scope) {
                let role = canonical_method_role(&method);
                let prim_role = scheme_info_to_role(info);
                let schema_callee = format!("{}.{method}", info.qualified_name);
                let schema = resolve_call_schema(&schema_callee, args.len(), &self.schemes);
                let default_secret_idx = match (prim_role, role) {
                    (PrimitiveRole::Aead | PrimitiveRole::SymEnc, Some("encrypt" | "decrypt")) => {
                        Some(0)
                    }
                    (PrimitiveRole::Pke, Some("decrypt")) => Some(0),
                    (PrimitiveRole::Kem, Some("decapsulate")) => Some(0),
                    (PrimitiveRole::Mac, Some("tag" | "verify")) => Some(0),
                    (PrimitiveRole::Signature, Some("sign")) => Some(0),
                    _ => None,
                };
                if default_secret_idx.is_some() {
                    if let Some(idx) = schema.key_idx.or(default_secret_idx) {
                        let declared_key_name = schema.key_idx.and_then(|ki| {
                            find_scheme_method_info(info, &method, role)
                                .and_then(|m| m.params.get(ki))
                                .map(|p| p.name.as_str())
                        });
                        if let Some(arg) = args
                            .iter()
                            .find(|a| {
                                a.name.as_deref().is_some_and(|n| {
                                    is_secret_kwarg_name(n) || declared_key_name == Some(n)
                                })
                            })
                            .or_else(|| nth_positional_arg(args, idx))
                        {
                            collect_param_idents(&arg.value.node, params, out);
                        }
                    }
                }
                return;
            }
        }

        // Skip primitive key-slot fallback if shadowed by a user definition.
        if self.is_shadowed_by_user_def(callee, &empty, scope) {
            return;
        }

        let last = canon_path.rsplit('.').next().unwrap_or(&canon_path);
        let lower_last = last.to_ascii_lowercase();
        let mrole = canonical_method_role(&lower_last);

        // Exact stdlib primitive role lookup (declared schemes were handled above).
        // Unannotated user identifiers (e.g. `aes_fake`, `hmac_evil`, `mac_machine`,
        // `Machine.verify`) resolve to `PrimitiveRole::Unknown` and fail closed.
        let empty_schemes = BTreeMap::new();
        let schema = resolve_call_schema(&canon_path, args.len(), &empty_schemes);
        let is_keygen =
            matches!(mrole, Some("keygen" | "setup")) || lower_last == "kem_keygen";
        let is_secret_key_call = match schema.role {
            PrimitiveRole::Aead | PrimitiveRole::SymEnc | PrimitiveRole::Mac => true,
            PrimitiveRole::Kdf | PrimitiveRole::Prf => true,
            PrimitiveRole::Pke => {
                mrole == Some("decrypt") || matches!(lower_last.as_str(), "pke_dec" | "adec")
            }
            PrimitiveRole::Kem => mrole == Some("decapsulate") || lower_last == "kem_decaps",
            PrimitiveRole::Signature => mrole == Some("sign") || lower_last == "ds_sign",
            PrimitiveRole::Hash | PrimitiveRole::Otp | PrimitiveRole::Unknown => {
                // Exact `aead_seal` compatibility (`w5_infoflow_tests.rs:941`).
                lower_last == "aead_seal"
            }
        };
        if !is_secret_key_call || is_keygen {
            return;
        }

        // Canonical schema resolution for named-argument reordering on exact stdlib calls
        // (intentionally exclude `pke_enc`/`aenc` because slot 0 is a public key).
        if !matches!(lower_last.as_str(), "pke_enc" | "aenc") {
            if let Ok(resolved) = resolve_call_args_aead_flex(&canon_path, args) {
                if let Some(key_indices) = hiding_key_arg_indices(&canon_path, resolved.len()) {
                    for &idx in key_indices {
                        if let Some(expr) = resolved.get(idx) {
                            collect_param_idents(expr, params, out);
                        }
                    }
                    return;
                }
                let dec_idx = match lower_last.as_str() {
                    "sdec" => match resolved.len() {
                        2 => Some(1),
                        3 | 4 => Some(0),
                        _ => None,
                    },
                    "aead_dec" | "aead_decrypt" | "aes_gcm_dec" | "decrypt" | "pke_dec"
                    | "adec" => Some(0),
                    _ => None,
                };
                if let Some(idx) = dec_idx {
                    if let Some(expr) = resolved.get(idx) {
                        collect_param_idents(expr, params, out);
                    }
                    return;
                }
            }
        }

        // Positional fallback strictly from `ResolvedCallSchema` (or exact `aead_seal`).
        let secret_idx = schema
            .key_idx
            .or_else(|| (lower_last == "aead_seal").then_some(0));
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
        let mut abort_pc: Option<OwnedPc> = None;
        for ps in stmts {
            let prev_span = self.current_span;
            self.current_span = pick_span(ps.span, prev_span);
            let step_out = match &ps.node {
                ProtoStmt::State(entries) => {
                    for (k, v) in entries {
                        let prev_t = self.call_term_pc.take();
                        let val = self.eval_expr_val(&v.node, env, cur_pc.as_ref());
                        let ct = self.call_term_pc.take();
                        self.call_term_pc = prev_t;
                        self.commit_consumed_masks(env);
                        let mut stored = val;
                        if is_zero_expr_in_env(&v.node, env) {
                            stored.is_known_zero = true;
                        }
                        if stored.label() == Label::Secret && self.emit_effects {
                            self.secret_vars.insert(k.clone());
                        }
                        let scope = self.module_stack.clone();
                        let (is_crypto, is_pk) = self.is_trusted_crypto_init(&v.node, env, &scope);
                        if self.is_verified_pow_generator(&v.node, env) {
                            stored.is_verified_generator = true;
                        }
                        env.set_overwrite(k, stored);
                        if is_crypto {
                            env.trusted_crypto_owners.insert(k.clone());
                            if is_pk {
                                env.pk_crypto_owners.insert(k.clone());
                            }
                        }
                        if let Some(tpc) = ct {
                            abort_pc = Some(join_opt_pc(abort_pc.as_ref(), &tpc));
                            term_pc = Some(join_opt_pc(term_pc.as_ref(), &tpc));
                            cur_pc = join_owned_pc(&cur_pc, &tpc);
                        }
                    }
                    BlockOutcome::normal()
                }
                ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                    self.visit_proto_stmts(proto, body, env, cur_pc.as_ref())
                }
                ProtoStmt::LoopRound { var, range, body } => {
                    let prev_t = self.call_term_pc.take();
                    let range_val = self.eval_expr_val(&range.node, env, cur_pc.as_ref());
                    let ct = self.call_term_pc.take();
                    self.call_term_pc = prev_t;
                    self.commit_consumed_masks(env);
                    let mut loop_pc = join_pc(cur_pc.as_ref(), &range_val, &range.node, env);
                    if let Some(tpc) = &ct {
                        loop_pc = join_owned_pc(&loop_pc, tpc);
                    }
                    let elem_val =
                        FlowVal::public().apply_pc(loop_pc.label, loop_pc.origin.as_deref());

                    let prev_emit = self.emit_effects;
                    self.emit_effects = false;
                    self.in_loop_fixpoint += 1;
                    self.fixpoint_epoch_counter += 1;
                    let prev_epoch = self.current_fixpoint_epoch;
                    self.current_fixpoint_epoch = self.fixpoint_epoch_counter;

                    let mut iter_env = env.clone();
                    let mut loop_term_pc: Option<OwnedPc> = ct.clone();
                    let mut loop_abort_pc: Option<OwnedPc> = ct;
                    let mut converged = false;
                    for _ in 0..MAX_LOOP_FIXPOINT_ITERS {
                        let before = iter_env.clone();
                        let before_term = loop_term_pc.clone();
                        let before_abort = loop_abort_pc.clone();
                        let mut body_env = iter_env.clone();
                        let prev_var = body_env.labels.insert(var.clone(), elem_val.clone());
                        let was_bound = body_env.locally_bound.insert(var.clone());
                        let out =
                            self.visit_proto_stmts(proto, body, &mut body_env, loop_pc.as_ref());
                        if let Some(old) = prev_var {
                            body_env.labels.insert(var.clone(), old);
                        } else {
                            body_env.labels.remove(var);
                        }
                        if !was_bound {
                            body_env.locally_bound.remove(var);
                        }
                        if let Some(tpc) = out.term_pc {
                            loop_term_pc = Some(join_opt_pc(loop_term_pc.as_ref(), &tpc));
                        }
                        if let Some(apc) = out.abort_pc {
                            loop_abort_pc = Some(join_opt_pc(loop_abort_pc.as_ref(), &apc));
                        }
                        merge_env(&mut iter_env, &body_env);
                        if iter_env == before
                            && loop_term_pc == before_term
                            && loop_abort_pc == before_abort
                        {
                            converged = true;
                            break;
                        }
                    }

                    if !converged {
                        self.fail_closed_non_convergent_proto_loop(
                            body,
                            &mut iter_env,
                            &mut loop_term_pc,
                            &mut loop_abort_pc,
                        );
                    }

                    self.emit_effects = prev_emit;
                    if self.emit_effects {
                        let mut final_env = iter_env.clone();
                        let prev_var = final_env.labels.insert(var.clone(), elem_val);
                        let was_bound = final_env.locally_bound.insert(var.clone());
                        let out =
                            self.visit_proto_stmts(proto, body, &mut final_env, loop_pc.as_ref());
                        if let Some(old) = prev_var {
                            final_env.labels.insert(var.clone(), old);
                        } else {
                            final_env.labels.remove(var);
                        }
                        if !was_bound {
                            final_env.locally_bound.remove(var);
                        }
                        if let Some(tpc) = out.term_pc {
                            loop_term_pc = Some(join_opt_pc(loop_term_pc.as_ref(), &tpc));
                        }
                        if let Some(apc) = out.abort_pc {
                            loop_abort_pc = Some(join_opt_pc(loop_abort_pc.as_ref(), &apc));
                        }
                        merge_env(&mut iter_env, &final_env);
                    }
                    self.current_fixpoint_epoch = prev_epoch;
                    self.in_loop_fixpoint -= 1;
                    merge_env(env, &iter_env);
                    BlockOutcome {
                        terminated: false,
                        term_pc: loop_term_pc,
                        abort_pc: loop_abort_pc,
                    }
                }
                ProtoStmt::PartyBlock { party, body } => {
                    self.visit_stmts(proto, Some(party.as_str()), body, env, cur_pc.as_ref())
                }
                ProtoStmt::SendArrow { from, to, msg } => {
                    let sink = format!("{from} -> {to}");
                    let fallback = pick_span(msg.span, ps.span);
                    let prev_t = self.call_term_pc.take();
                    self.check_sink_spanned(proto, &sink, msg, fallback, env, cur_pc.as_ref());
                    let ct = self.call_term_pc.take();
                    self.call_term_pc = prev_t;
                    self.commit_consumed_masks(env);
                    BlockOutcome {
                        terminated: false,
                        term_pc: ct.clone(),
                        abort_pc: ct,
                    }
                }
                ProtoStmt::OnHandler { guard, body, .. } => {
                    let mut handler_pc = OwnedPc::from_pc(cur_pc.as_ref());
                    let mut handler_abort = None;
                    if let Some(g) = guard {
                        let prev_t = self.call_term_pc.take();
                        let g_val = self.eval_expr_val(&g.node, env, cur_pc.as_ref());
                        let ct = self.call_term_pc.take();
                        self.call_term_pc = prev_t;
                        self.commit_consumed_masks(env);
                        handler_pc = join_pc(cur_pc.as_ref(), &g_val, &g.node, env);
                        if let Some(tpc) = ct {
                            handler_pc = join_owned_pc(&handler_pc, &tpc);
                            handler_abort = Some(tpc);
                        }
                    }
                    let mut handler_env = env.clone();
                    let _ =
                        self.visit_stmts(proto, None, body, &mut handler_env, handler_pc.as_ref());
                    BlockOutcome {
                        terminated: false,
                        term_pc: handler_abort.clone(),
                        abort_pc: handler_abort,
                    }
                }
                ProtoStmt::Stmt(s) => {
                    self.visit_stmt(proto, None, s, ps.span, env, cur_pc.as_ref())
                }
            };
            self.current_span = prev_span;
            if let Some(tpc) = step_out.term_pc {
                cur_pc = join_owned_pc(&cur_pc, &tpc);
                term_pc = Some(join_opt_pc(term_pc.as_ref(), &tpc));
            }
            if let Some(apc) = step_out.abort_pc {
                abort_pc = Some(join_opt_pc(abort_pc.as_ref(), &apc));
            }
            if step_out.terminated {
                return BlockOutcome {
                    terminated: true,
                    term_pc,
                    abort_pc,
                };
            }
        }
        BlockOutcome {
            terminated: false,
            term_pc,
            abort_pc,
        }
    }

    fn fail_closed_non_convergent_proto_loop(
        &self,
        body: &[Spanned<ProtoStmt>],
        env: &mut ScopeEnv,
        term_pc: &mut Option<OwnedPc>,
        abort_pc: &mut Option<OwnedPc>,
    ) {
        let mut assigned = BTreeSet::new();
        let mut has_abort = false;
        collect_assigned_and_aborts_in_proto(body, &mut assigned, &mut has_abort);
        let taint = FlowVal::secret(Some("<loop_non_convergent>".to_string()));
        for name in assigned {
            env.set_overwrite(name, taint.clone());
        }
        if has_abort {
            let apc = OwnedPc {
                label: Label::Secret,
                origin: Some("<loop_non_convergent>".to_string()),
            };
            *term_pc = Some(join_opt_pc(term_pc.as_ref(), &apc));
            *abort_pc = Some(join_opt_pc(abort_pc.as_ref(), &apc));
        }
    }

    fn fail_closed_non_convergent_stmt_loop(
        &self,
        body: &[Spanned<Stmt>],
        env: &mut ScopeEnv,
        term_pc: &mut Option<OwnedPc>,
        abort_pc: &mut Option<OwnedPc>,
    ) {
        let mut assigned = BTreeSet::new();
        let mut has_abort = false;
        collect_assigned_and_aborts_in_stmts(body, &mut assigned, &mut has_abort);
        let taint = FlowVal::secret(Some("<loop_non_convergent>".to_string()));
        for name in assigned {
            env.set_overwrite(name, taint.clone());
        }
        if has_abort {
            let apc = OwnedPc {
                label: Label::Secret,
                origin: Some("<loop_non_convergent>".to_string()),
            };
            *term_pc = Some(join_opt_pc(term_pc.as_ref(), &apc));
            *abort_pc = Some(join_opt_pc(abort_pc.as_ref(), &apc));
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
        let mut abort_pc: Option<OwnedPc> = None;
        for s in stmts {
            let out = self.visit_stmt(proto, party, &s.node, s.span, env, cur_pc.as_ref());
            if let Some(tpc) = out.term_pc {
                cur_pc = join_owned_pc(&cur_pc, &tpc);
                term_pc = Some(join_opt_pc(term_pc.as_ref(), &tpc));
            }
            if let Some(apc) = out.abort_pc {
                abort_pc = Some(join_opt_pc(abort_pc.as_ref(), &apc));
            }
            if out.terminated {
                return BlockOutcome {
                    terminated: true,
                    term_pc,
                    abort_pc,
                };
            }
        }
        BlockOutcome {
            terminated: false,
            term_pc,
            abort_pc,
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
        let prev_term = self.call_term_pc.take();
        let prev_span = self.current_span;
        self.current_span = pick_span(stmt_span, prev_span);
        let mut out = self.visit_stmt_inner(proto, party, stmt, stmt_span, env, pc);
        self.current_span = prev_span;
        if let Some(ct) = self.call_term_pc.take() {
            out.term_pc = Some(join_opt_pc(out.term_pc.as_ref(), &ct));
            out.abort_pc = Some(join_opt_pc(out.abort_pc.as_ref(), &ct));
        }
        self.call_term_pc = prev_term;
        out
    }

    fn visit_stmt_inner(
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
                let scope = self.module_stack.clone();
                if let Some(annot_ty) = ty {
                    let mut fvis = BTreeSet::new();
                    if self.is_secret_type_resolved(annot_ty, &scope, &mut fvis)
                        && val.label() != Label::Declassified
                    {
                        let orig = val.secret_origin().map(str::to_string).or_else(|| {
                            let mut ids = Vec::new();
                            collect_pattern_idents(pattern, &mut ids);
                            ids.into_iter().next()
                        });
                        if matches!(val.kind, FlowKind::Record(..)) {
                            let mut fv_vis = BTreeSet::new();
                            let typed_val = self.flow_val_for_type(
                                annot_ty,
                                orig.as_deref().unwrap_or("secret"),
                                &scope,
                                &mut fv_vis,
                            );
                            val = FlowVal::join(&val, &typed_val);
                        } else {
                            val = FlowVal::secret(orig);
                        }
                    }
                }
                if val.label() == Label::Declassified && self.emit_effects {
                    for id in self.collect_declassified_idents(&value.node, env, &scope) {
                        self.declassified_vars.insert(id);
                    }
                }
                if is_zero_expr_in_env(&value.node, env) {
                    val.is_known_zero = true;
                }
                if is_literal_expr(&value.node) {
                    val.is_known_constant = true;
                }
                if !pc.is_secret() && self.is_verified_pow_generator(&value.node, env) {
                    val.is_verified_generator = true;
                }
                let (is_crypto, is_pk) = self.is_trusted_crypto_init(&value.node, env, &scope);
                self.bind_pattern_val(pattern, &val, env, pc, true);
                if let Pattern::Ident(name) = pattern {
                    if is_crypto {
                        env.trusted_crypto_owners.insert(name.clone());
                        if is_pk {
                            env.pk_crypto_owners.insert(name.clone());
                        }
                    }
                }
                BlockOutcome::normal()
            }
            Stmt::Sample { pattern, dist } => {
                let (is_hiding, dist_is_secret) = self.eval_sample_dist(&dist.node, env, pc);
                self.commit_consumed_masks(env);
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for var in bound {
                    let is_pub_coin = party.is_some_and(|p| {
                        self.published_public_coins
                            .contains(&(p.to_string(), var.clone()))
                    });
                    let mut val = if is_hiding {
                        // Calls like `(C_r, wit) <-$ enc.encrypt_batch(...)` produce public
                        // ciphertexts/proofs alongside optional secret witness components.
                        if is_secret_name(&var) {
                            FlowVal::secret(Some(var.clone()))
                        } else {
                            FlowVal::public()
                        }
                    } else if is_pub_coin {
                        // Verifier challenge that is actually published bare in this protocol.
                        FlowVal::public()
                    } else {
                        // Direct random sampling (`r <-$ Z_q`, `k <-$ uniform(...)`) creates
                        // a fresh secret coin / one-time pad mask.
                        FlowVal::secret(Some(var.clone()))
                    };
                    val = val.apply_pc(pc.label, pc.origin);
                    // Fresh random sampling yields an unnarrowed full-domain secret mask.
                    if !is_hiding && !is_pub_coin && !pc.is_secret() && !dist_is_secret {
                        val.is_narrowed = false;
                        let mid = self.alloc_mask_id(&var, pick_span(dist.span, stmt_span));
                        env.spent_masks.remove(&mid);
                        val.mask_id = Some(mid);
                    }
                    if val.label() == Label::Secret && self.emit_effects {
                        self.secret_vars.insert(var.clone());
                    }
                    env.set_overwrite(&var, val);
                }
                BlockOutcome::normal()
            }
            Stmt::Recv {
                pattern, source, ..
            } => {
                let val = self.eval_expr_val(&source.node, env, pc);
                self.commit_consumed_masks(env);
                self.bind_pattern_val(pattern, &val, env, pc, true);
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
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                let cond_val = self.eval_expr_val(&cond.node, env, pc);
                self.commit_consumed_masks(env);
                let joined = join_pc(pc, &cond_val, &cond.node, env);
                let abort = if joined.is_secret() {
                    Some(joined)
                } else {
                    None
                };
                BlockOutcome {
                    terminated: false,
                    term_pc: abort.clone(),
                    abort_pc: abort,
                }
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
                    abort_pc: None,
                }
            }
            Stmt::Abort(_) => {
                let abort = if pc.is_secret() {
                    Some(OwnedPc::from_pc(pc))
                } else {
                    None
                };
                BlockOutcome {
                    terminated: true,
                    term_pc: abort.clone(),
                    abort_pc: abort,
                }
            }
            Stmt::Break(opt_expr) => {
                if let Some(expr) = opt_expr {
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
                    abort_pc: None,
                }
            }
            Stmt::Continue => BlockOutcome {
                terminated: true,
                term_pc: if pc.is_secret() {
                    Some(OwnedPc::from_pc(pc))
                } else {
                    None
                },
                abort_pc: None,
            },
            Stmt::For { var, iter, body } => {
                let iter_val = self.eval_expr_val(&iter.node, env, pc);
                let iter_call_term = self.call_term_pc.take();
                self.commit_consumed_masks(env);
                let mut loop_pc = join_pc(pc, &iter_val, &iter.node, env);
                if let Some(tpc) = &iter_call_term {
                    loop_pc = join_owned_pc(&loop_pc, tpc);
                }
                let elem_val = iter_val
                    .as_scalar()
                    .apply_pc(loop_pc.label, loop_pc.origin.as_deref());

                let prev_emit = self.emit_effects;
                self.emit_effects = false;
                self.in_loop_fixpoint += 1;
                self.fixpoint_epoch_counter += 1;
                let prev_epoch = self.current_fixpoint_epoch;
                self.current_fixpoint_epoch = self.fixpoint_epoch_counter;

                let mut iter_env = env.clone();
                let mut loop_term_pc: Option<OwnedPc> = iter_call_term.clone();
                let mut loop_abort_pc: Option<OwnedPc> = iter_call_term;
                let mut converged = false;
                for _ in 0..MAX_LOOP_FIXPOINT_ITERS {
                    let before = iter_env.clone();
                    let before_term = loop_term_pc.clone();
                    let before_abort = loop_abort_pc.clone();
                    let mut body_env = iter_env.clone();
                    self.bind_pattern_val(var, &elem_val, &mut body_env, loop_pc.as_ref(), true);
                    let out =
                        self.visit_stmts(proto, party, body, &mut body_env, loop_pc.as_ref());
                    if let Some(tpc) = out.term_pc {
                        loop_term_pc = Some(join_opt_pc(loop_term_pc.as_ref(), &tpc));
                    }
                    if let Some(apc) = out.abort_pc {
                        loop_abort_pc = Some(join_opt_pc(loop_abort_pc.as_ref(), &apc));
                    }
                    merge_env(&mut iter_env, &body_env);
                    if iter_env == before
                        && loop_term_pc == before_term
                        && loop_abort_pc == before_abort
                    {
                        converged = true;
                        break;
                    }
                }
                if !converged {
                    self.fail_closed_non_convergent_stmt_loop(
                        body,
                        &mut iter_env,
                        &mut loop_term_pc,
                        &mut loop_abort_pc,
                    );
                }
                self.emit_effects = prev_emit;
                if self.emit_effects {
                    let mut final_env = iter_env.clone();
                    self.bind_pattern_val(var, &elem_val, &mut final_env, loop_pc.as_ref(), true);
                    let out =
                        self.visit_stmts(proto, party, body, &mut final_env, loop_pc.as_ref());
                    if let Some(tpc) = out.term_pc {
                        loop_term_pc = Some(join_opt_pc(loop_term_pc.as_ref(), &tpc));
                    }
                    if let Some(apc) = out.abort_pc {
                        loop_abort_pc = Some(join_opt_pc(loop_abort_pc.as_ref(), &apc));
                    }
                    merge_env(&mut iter_env, &final_env);
                }
                self.current_fixpoint_epoch = prev_epoch;
                self.in_loop_fixpoint -= 1;
                merge_env(env, &iter_env);
                BlockOutcome {
                    terminated: false,
                    term_pc: loop_term_pc,
                    abort_pc: loop_abort_pc,
                }
            }
            Stmt::While { cond, body, .. } => {
                let prev_emit = self.emit_effects;
                self.emit_effects = false;
                self.in_loop_fixpoint += 1;
                self.fixpoint_epoch_counter += 1;
                let prev_epoch = self.current_fixpoint_epoch;
                self.current_fixpoint_epoch = self.fixpoint_epoch_counter;

                let mut iter_env = env.clone();
                let mut loop_pc = OwnedPc::from_pc(pc);
                let mut loop_term_pc: Option<OwnedPc> = None;
                let mut loop_abort_pc: Option<OwnedPc> = None;
                let mut converged = false;
                for _ in 0..MAX_LOOP_FIXPOINT_ITERS {
                    let before = iter_env.clone();
                    let before_pc = loop_pc.clone();
                    let before_term = loop_term_pc.clone();
                    let before_abort = loop_abort_pc.clone();
                    let cond_val = self.eval_expr_val(&cond.node, &iter_env, pc);
                    let cond_call_term = self.call_term_pc.take();
                    self.commit_consumed_masks(&mut iter_env);
                    loop_pc = join_pc(loop_pc.as_ref(), &cond_val, &cond.node, &iter_env);
                    if let Some(tpc) = cond_call_term {
                        loop_pc = join_owned_pc(&loop_pc, &tpc);
                        loop_term_pc = Some(join_opt_pc(loop_term_pc.as_ref(), &tpc));
                        loop_abort_pc = Some(join_opt_pc(loop_abort_pc.as_ref(), &tpc));
                    }
                    let mut body_env = iter_env.clone();
                    let out =
                        self.visit_stmts(proto, party, body, &mut body_env, loop_pc.as_ref());
                    if let Some(tpc) = out.term_pc {
                        loop_term_pc = Some(join_opt_pc(loop_term_pc.as_ref(), &tpc));
                    }
                    if let Some(apc) = out.abort_pc {
                        loop_abort_pc = Some(join_opt_pc(loop_abort_pc.as_ref(), &apc));
                    }
                    merge_env(&mut iter_env, &body_env);
                    if iter_env == before
                        && loop_pc == before_pc
                        && loop_term_pc == before_term
                        && loop_abort_pc == before_abort
                    {
                        converged = true;
                        break;
                    }
                }
                if !converged {
                    self.fail_closed_non_convergent_stmt_loop(
                        body,
                        &mut iter_env,
                        &mut loop_term_pc,
                        &mut loop_abort_pc,
                    );
                }
                self.emit_effects = prev_emit;
                if self.emit_effects {
                    let cond_val = self.eval_expr_val(&cond.node, &iter_env, pc);
                    let cond_call_term = self.call_term_pc.take();
                    self.commit_consumed_masks(&mut iter_env);
                    loop_pc = join_pc(loop_pc.as_ref(), &cond_val, &cond.node, &iter_env);
                    if let Some(tpc) = cond_call_term {
                        loop_pc = join_owned_pc(&loop_pc, &tpc);
                        loop_term_pc = Some(join_opt_pc(loop_term_pc.as_ref(), &tpc));
                        loop_abort_pc = Some(join_opt_pc(loop_abort_pc.as_ref(), &tpc));
                    }
                    let mut final_env = iter_env.clone();
                    let out =
                        self.visit_stmts(proto, party, body, &mut final_env, loop_pc.as_ref());
                    if let Some(tpc) = out.term_pc {
                        loop_term_pc = Some(join_opt_pc(loop_term_pc.as_ref(), &tpc));
                    }
                    if let Some(apc) = out.abort_pc {
                        loop_abort_pc = Some(join_opt_pc(loop_abort_pc.as_ref(), &apc));
                    }
                    merge_env(&mut iter_env, &final_env);
                }
                self.current_fixpoint_epoch = prev_epoch;
                self.in_loop_fixpoint -= 1;
                merge_env(env, &iter_env);
                BlockOutcome {
                    terminated: false,
                    term_pc: loop_term_pc,
                    abort_pc: loop_abort_pc,
                }
            }
            Stmt::Loop { body } => {
                let prev_emit = self.emit_effects;
                self.emit_effects = false;
                self.in_loop_fixpoint += 1;
                self.fixpoint_epoch_counter += 1;
                let prev_epoch = self.current_fixpoint_epoch;
                self.current_fixpoint_epoch = self.fixpoint_epoch_counter;

                let mut iter_env = env.clone();
                let mut loop_term_pc: Option<OwnedPc> = None;
                let mut loop_abort_pc: Option<OwnedPc> = None;
                let mut converged = false;
                for _ in 0..MAX_LOOP_FIXPOINT_ITERS {
                    let before = iter_env.clone();
                    let before_term = loop_term_pc.clone();
                    let before_abort = loop_abort_pc.clone();
                    let mut body_env = iter_env.clone();
                    let out = self.visit_stmts(proto, party, body, &mut body_env, pc);
                    if let Some(tpc) = out.term_pc {
                        loop_term_pc = Some(join_opt_pc(loop_term_pc.as_ref(), &tpc));
                    }
                    if let Some(apc) = out.abort_pc {
                        loop_abort_pc = Some(join_opt_pc(loop_abort_pc.as_ref(), &apc));
                    }
                    merge_env(&mut iter_env, &body_env);
                    if iter_env == before
                        && loop_term_pc == before_term
                        && loop_abort_pc == before_abort
                    {
                        converged = true;
                        break;
                    }
                }
                if !converged {
                    self.fail_closed_non_convergent_stmt_loop(
                        body,
                        &mut iter_env,
                        &mut loop_term_pc,
                        &mut loop_abort_pc,
                    );
                }
                self.emit_effects = prev_emit;
                if self.emit_effects {
                    let mut final_env = iter_env.clone();
                    let out = self.visit_stmts(proto, party, body, &mut final_env, pc);
                    if let Some(tpc) = out.term_pc {
                        loop_term_pc = Some(join_opt_pc(loop_term_pc.as_ref(), &tpc));
                    }
                    if let Some(apc) = out.abort_pc {
                        loop_abort_pc = Some(join_opt_pc(loop_abort_pc.as_ref(), &apc));
                    }
                    merge_env(&mut iter_env, &final_env);
                }
                self.current_fixpoint_epoch = prev_epoch;
                self.in_loop_fixpoint -= 1;
                merge_env(env, &iter_env);
                BlockOutcome {
                    terminated: false,
                    term_pc: loop_term_pc,
                    abort_pc: loop_abort_pc,
                }
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let cond_val = self.eval_expr_val(&cond.node, env, pc);
                let cond_call_term = self.call_term_pc.take();
                self.commit_consumed_masks(env);
                let mut branch_pc = join_pc(pc, &cond_val, &cond.node, env);
                if let Some(tpc) = &cond_call_term {
                    branch_pc = join_owned_pc(&branch_pc, tpc);
                }
                let mut then_env = env.clone();
                let then_out =
                    self.visit_stmts(proto, party, then_branch, &mut then_env, branch_pc.as_ref());
                let (else_out, else_env_opt) = if let Some(eb) = else_branch {
                    let mut else_env = env.clone();
                    let out =
                        self.visit_stmts(proto, party, eb, &mut else_env, branch_pc.as_ref());
                    (out, Some(else_env))
                } else {
                    (BlockOutcome::normal(), None)
                };

                let mut out_term_pc: Option<OwnedPc> = cond_call_term.clone();
                let mut out_abort_pc: Option<OwnedPc> = cond_call_term;
                if let Some(tpc) = then_out.term_pc {
                    out_term_pc = Some(join_opt_pc(out_term_pc.as_ref(), &tpc));
                }
                if let Some(tpc) = else_out.term_pc {
                    out_term_pc = Some(join_opt_pc(out_term_pc.as_ref(), &tpc));
                }
                if let Some(apc) = then_out.abort_pc {
                    out_abort_pc = Some(join_opt_pc(out_abort_pc.as_ref(), &apc));
                }
                if let Some(apc) = else_out.abort_pc {
                    out_abort_pc = Some(join_opt_pc(out_abort_pc.as_ref(), &apc));
                }

                if then_out.terminated && else_out.terminated {
                    if branch_pc.is_secret() {
                        out_term_pc = Some(join_opt_pc(out_term_pc.as_ref(), &branch_pc));
                    }
                    return BlockOutcome {
                        terminated: true,
                        term_pc: out_term_pc,
                        abort_pc: out_abort_pc,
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
                    abort_pc: out_abort_pc,
                }
            }
            Stmt::Match { scrutinee, arms } => {
                let scrut_val = self.eval_expr_val(&scrutinee.node, env, pc);
                let scrut_call_term = self.call_term_pc.take();
                self.commit_consumed_masks(env);
                let mut arm_pc = join_pc(pc, &scrut_val, &scrutinee.node, env);
                if let Some(tpc) = &scrut_call_term {
                    arm_pc = join_owned_pc(&arm_pc, tpc);
                }
                let pat_val = scrut_val
                    .as_scalar()
                    .apply_pc(arm_pc.label, arm_pc.origin.as_deref());
                let base = env.clone();
                let mut any_terminated = false;
                let mut all_terminated = !arms.is_empty();
                let mut out_term_pc: Option<OwnedPc> = scrut_call_term.clone();
                let mut out_abort_pc: Option<OwnedPc> = scrut_call_term;
                for (pat, arm_body) in arms {
                    let mut arm_env = base.clone();
                    self.bind_pattern_val(pat, &pat_val, &mut arm_env, arm_pc.as_ref(), true);
                    let out =
                        self.visit_stmts(proto, party, arm_body, &mut arm_env, arm_pc.as_ref());
                    if let Some(tpc) = out.term_pc {
                        out_term_pc = Some(join_opt_pc(out_term_pc.as_ref(), &tpc));
                    }
                    if let Some(apc) = out.abort_pc {
                        out_abort_pc = Some(join_opt_pc(out_abort_pc.as_ref(), &apc));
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
                    abort_pc: out_abort_pc,
                }
            }
            Stmt::Expr(e) => {
                let scope = self.module_stack.clone();
                if !pc.is_secret()
                    && self.is_effective_declassify_call(&e.node, env, &scope)
                    && self.emit_effects
                {
                    let _ = self.eval_expr_val(&e.node, env, pc);
                    self.commit_consumed_masks(env);
                    for id in self.collect_declassified_idents(&e.node, env, &scope) {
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
            Stmt::Yield(e) | Stmt::StepRound { round: e } | Stmt::Deliver { msg: e, .. } => {
                let _ = self.eval_expr_val(&e.node, env, pc);
                self.commit_consumed_masks(env);
                BlockOutcome::normal()
            }
            Stmt::Print(es) | Stmt::Log(es) => {
                for e in es {
                    let _ = self.eval_expr_val(&e.node, env, pc);
                }
                self.commit_consumed_masks(env);
                BlockOutcome::normal()
            }
            Stmt::Plot { args } => {
                for a in args {
                    let _ = self.eval_expr_val(&a.value.node, env, pc);
                }
                self.commit_consumed_masks(env);
                BlockOutcome::normal()
            }
            Stmt::Time { expr, iters, .. } => {
                let _ = self.eval_expr_val(&expr.node, env, pc);
                if let Some(it) = iters {
                    let _ = self.eval_expr_val(&it.node, env, pc);
                }
                self.commit_consumed_masks(env);
                BlockOutcome::normal()
            }
            Stmt::BigO { target, vary } => {
                let _ = self.eval_expr_val(&target.node, env, pc);
                for (_, v) in vary {
                    let _ = self.eval_expr_val(&v.node, env, pc);
                }
                self.commit_consumed_masks(env);
                BlockOutcome::normal()
            }
        }
    }

    fn bind_pattern_val(
        &mut self,
        pat: &Pattern,
        val: &FlowVal,
        env: &mut ScopeEnv,
        pc: PcState<'_>,
        overwrite: bool,
    ) {
        match pat {
            Pattern::Ident(var) => {
                if val.label() == Label::Declassified && self.emit_effects {
                    self.declassified_vars.insert(var.clone());
                } else if val.label() == Label::Secret && self.emit_effects {
                    self.secret_vars.insert(var.clone());
                }
                if overwrite {
                    env.set_overwrite(var.clone(), val.clone());
                } else {
                    let merged = match env.get(var) {
                        Some(existing) => FlowVal::join(existing, val),
                        None => val.clone(),
                    };
                    env.set_overwrite(var.clone(), merged);
                }
            }
            Pattern::Tuple(ps) => {
                if let FlowKind::Tuple(vs) = &val.kind {
                    if ps.len() == vs.len() {
                        for (p, v) in ps.iter().zip(vs.iter()) {
                            self.bind_pattern_val(p, v, env, pc, overwrite);
                        }
                        return;
                    }
                }
                let scalar = val.as_scalar();
                for p in ps {
                    self.bind_pattern_val(p, &scalar, env, pc, overwrite);
                }
            }
            Pattern::Constructor { args, .. } => {
                let scalar = val.as_scalar();
                for p in args {
                    self.bind_pattern_val(p, &scalar, env, pc, overwrite);
                }
            }
            Pattern::Index { base, index } => {
                let idx_val = self.eval_expr_val(&index.node, env, pc);
                let elem_val = FlowVal::join(val, &idx_val);
                if let Some(existing) = env.get(base).cloned() {
                    let updated = match (existing.kind.clone(), &index.node) {
                        (FlowKind::Tuple(mut elems), Expr::Int(i))
                            if *i >= 0 && (*i as usize) < elems.len() && !pc.is_secret() =>
                        {
                            elems[*i as usize] = elem_val;
                            FlowVal::tuple(elems)
                        }
                        (FlowKind::Record(mut fields), Expr::Str(k)) if !pc.is_secret() => {
                            fields.insert(k.clone(), elem_val);
                            FlowVal::record(fields)
                        }
                        _ => FlowVal::join(&existing, &elem_val.as_scalar()),
                    };
                    if updated.label() == Label::Secret && self.emit_effects {
                        self.secret_vars.insert(base.clone());
                    }
                    env.set_overwrite(base.clone(), updated);
                } else {
                    let scalar = elem_val.as_scalar();
                    if scalar.label() == Label::Secret && self.emit_effects {
                        self.secret_vars.insert(base.clone());
                    }
                    env.set_overwrite(base.clone(), scalar);
                }
            }
            Pattern::Field { base, field } => {
                if let Some(existing) = env.get(base).cloned() {
                    let updated = match existing.kind.clone() {
                        FlowKind::Record(mut fields) if !pc.is_secret() => {
                            let new_f = if overwrite {
                                val.clone()
                            } else {
                                match fields.get(field) {
                                    Some(old) => FlowVal::join(old, val),
                                    None => val.clone(),
                                }
                            };
                            fields.insert(field.clone(), new_f);
                            FlowVal::record(fields)
                        }
                        FlowKind::Tuple(mut elems) if !pc.is_secret() => {
                            if let Ok(idx) = field.parse::<usize>() {
                                if idx < elems.len() {
                                    elems[idx] = if overwrite {
                                        val.clone()
                                    } else {
                                        FlowVal::join(&elems[idx], val)
                                    };
                                    FlowVal::tuple(elems)
                                } else {
                                    FlowVal::join(&existing, &val.as_scalar())
                                }
                            } else {
                                FlowVal::join(&existing, &val.as_scalar())
                            }
                        }
                        _ => FlowVal::join(&existing, &val.as_scalar()),
                    };
                    if updated.label() == Label::Secret && self.emit_effects {
                        self.secret_vars.insert(base.clone());
                    }
                    env.set_overwrite(base.clone(), updated);
                } else {
                    let scalar = val.as_scalar();
                    if scalar.label() == Label::Secret && self.emit_effects {
                        self.secret_vars.insert(base.clone());
                    }
                    env.set_overwrite(base.clone(), scalar);
                }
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
        let prev_span = self.current_span;
        self.current_span = span;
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
                    self.current_span = prev_span;
                    return;
                }
                let val = self.eval_expr_val(&expr.node, env, pc);
                if val.label() == Label::Declassified {
                    let scope = self.module_stack.clone();
                    for id in self.collect_declassified_idents(&expr.node, env, &scope) {
                        self.declassified_vars.insert(id);
                    }
                    self.current_span = prev_span;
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
        self.current_span = prev_span;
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

    /// Evaluates a `Stmt::Sample` distribution expression.
    /// Returns `(is_hiding_call, dist_is_secret)`.
    fn eval_sample_dist(&mut self, expr: &Expr, env: &ScopeEnv, pc: PcState<'_>) -> (bool, bool) {
        let Expr::Call {
            callee,
            using,
            args,
        } = expr
        else {
            let val = self.eval_expr_val(expr, env, pc);
            return (false, val.label() == Label::Secret);
        };
        let mut using_taint = FlowVal::public();
        for (_, u_expr) in using {
            let uv = self.eval_expr_val(&u_expr.node, env, pc);
            using_taint = FlowVal::join(&using_taint, &uv);
        }
        let scope = self.module_stack.clone();
        if let Expr::Lambda { params, body } = &callee.node {
            let def = ClosureDef {
                params: params.clone(),
                body: body.clone(),
                captured_env: env.clone(),
                module_scope: scope,
                fixpoint_epoch: if self.in_loop_fixpoint > 0 {
                    self.current_fixpoint_epoch
                } else {
                    0
                },
            };
            let val = self.eval_closure_def(None, def, args, env, pc);
            let combined = FlowVal::join(&val, &using_taint);
            return (combined.label() == Label::Public, combined.label() == Label::Secret);
        }
        if let Expr::Ident(name) = &callee.node {
            if env.locally_bound.contains(name) {
                let callee_val = env.get(name).cloned().unwrap_or_else(FlowVal::public);
                let val = self.eval_dynamic_callee_call(callee_val, args, &using_taint, env, pc);
                return (val.label() == Label::Public, val.label() == Label::Secret);
            }
        }
        if let Expr::Field { .. } = &callee.node {
            let raw = callee_path(&callee.node);
            let root = raw.split('.').next().unwrap_or(&raw);
            if env.locally_bound.contains(root) && !env.trusted_crypto_owners.contains(root) {
                let callee_val = self.eval_expr_val(&callee.node, env, pc);
                let val = self.eval_dynamic_callee_call(callee_val, args, &using_taint, env, pc);
                return (val.label() == Label::Public, val.label() == Label::Secret);
            }
        }
        if let Some(fn_key) = self.resolve_user_fn(&callee.node, env, &scope) {
            let val = self.eval_user_fn_call(&fn_key, args, env, pc);
            let combined = FlowVal::join(&val, &using_taint);
            return (combined.label() == Label::Public, combined.label() == Label::Secret);
        }
        if self.is_shadowed_by_user_def(&callee.node, env, &scope) {
            let mut acc = using_taint;
            for a in args {
                acc = FlowVal::join(&acc, &self.eval_expr_val(&a.value.node, env, pc));
            }
            return (false, acc.label() == Label::Secret);
        }
        if self.is_effective_hiding_callee(&callee.node, env, &scope) {
            let mut arg_vals = Vec::with_capacity(args.len());
            for a in args {
                arg_vals.push(self.eval_expr_val(&a.value.node, env, pc));
            }
            let hides = self.hiding_call_actually_hides(&callee.node, args, &arg_vals, env, &scope)
                && using_taint.label() != Label::Secret;
            let secret = !hides;
            return (hides, secret);
        }
        // Standard distributions (`uniform(Bits(128))`, etc.): evaluate args under pc.
        let mut arg_taint = using_taint;
        for a in args {
            arg_taint = FlowVal::join(&arg_taint, &self.eval_expr_val(&a.value.node, env, pc));
        }
        // `uniform(secret_bound)` is still a distribution, not a failed hiding call.
        let is_dist_ctor = matches!(
            callee_path(&callee.node).rsplit('.').next().unwrap_or(""),
            "uniform" | "sample" | "random" | "Bits" | "Byte" | "Bytes" | "Z_q" | "Set"
        );
        (false, !is_dist_ctor && arg_taint.label() == Label::Secret)
    }

    fn eval_dynamic_callee_call(
        &mut self,
        callee_val: FlowVal,
        args: &[CallArg],
        using_taint: &FlowVal,
        env: &ScopeEnv,
        pc: PcState<'_>,
    ) -> FlowVal {
        let arg_vals: Vec<(Option<String>, FlowVal)> = args
            .iter()
            .map(|a| (a.name.clone(), self.eval_expr_val(&a.value.node, env, pc)))
            .collect();
        if callee_val.has_callable() {
            let mut acc: Option<FlowVal> = None;
            let cls: Vec<usize> = callee_val.closures.iter().copied().collect();
            for cid in cls {
                let rv = self.eval_closure_call_with_vals(cid, &arg_vals, &env.spent_masks, pc);
                acc = Some(match acc {
                    Some(prev) => FlowVal::join(&prev, &rv),
                    None => rv,
                });
            }
            let fns: Vec<String> = callee_val.fn_refs.iter().cloned().collect();
            for fn_key in fns {
                let rv = self.eval_user_fn_call_with_vals(&fn_key, &arg_vals, env, pc);
                acc = Some(match acc {
                    Some(prev) => FlowVal::join(&prev, &rv),
                    None => rv,
                });
            }
            let mut res = acc.unwrap_or_else(FlowVal::public);
            // Join callee's own scalar label (e.g. `if sk == 0 then (() => 0) else (() => 1)()`).
            if callee_val.label() == Label::Secret {
                let callee_lbl =
                    FlowVal::secret(callee_val.secret_origin().map(str::to_string));
                res = FlowVal::join(&res, &callee_lbl);
            }
            if using_taint.label() == Label::Secret {
                res = FlowVal::join(&res, using_taint);
            }
            res
        } else {
            let mut arg_taint = using_taint.clone();
            for (_, av) in &arg_vals {
                arg_taint = FlowVal::join(&arg_taint, av);
            }
            FlowVal::join(&callee_val.as_scalar(), &arg_taint.as_scalar())
        }
    }

    fn eval_closure_call_with_vals(
        &mut self,
        closure_id: usize,
        arg_vals: &[(Option<String>, FlowVal)],
        caller_spent_masks: &BTreeSet<String>,
        pc: PcState<'_>,
    ) -> FlowVal {
        let Some(def) = self.closure_defs.get(closure_id).cloned() else {
            let mut acc = FlowVal::public();
            for (_, v) in arg_vals {
                acc = FlowVal::join(&acc, v);
            }
            return acc.apply_pc(pc.label, pc.origin);
        };
        self.eval_closure_def_with_vals(
            Some(closure_id),
            def,
            arg_vals.to_vec(),
            caller_spent_masks,
            pc,
        )
    }

    fn eval_closure_def(
        &mut self,
        closure_id: Option<usize>,
        def: ClosureDef,
        args: &[CallArg],
        caller_env: &ScopeEnv,
        pc: PcState<'_>,
    ) -> FlowVal {
        let arg_vals: Vec<(Option<String>, FlowVal)> = args
            .iter()
            .map(|a| {
                (
                    a.name.clone(),
                    self.eval_expr_val(&a.value.node, caller_env, pc),
                )
            })
            .collect();
        self.eval_closure_def_with_vals(closure_id, def, arg_vals, &caller_env.spent_masks, pc)
    }

    fn eval_closure_def_with_vals(
        &mut self,
        closure_id: Option<usize>,
        def: ClosureDef,
        arg_vals: Vec<(Option<String>, FlowVal)>,
        caller_spent_masks: &BTreeSet<String>,
        pc: PcState<'_>,
    ) -> FlowVal {

        // Collect all mask IDs reachable from caller args and captured env for consumption deltas.
        let mut tracked_masks = BTreeSet::new();
        for (_, v) in &arg_vals {
            v.any_mask_id_in_tree(&mut tracked_masks);
        }
        for v in def.captured_env.labels.values() {
            v.any_mask_id_in_tree(&mut tracked_masks);
        }

        let is_cycle = closure_id.is_some_and(|cid| self.closure_call_stack.contains(&cid));
        if is_cycle
            || self.call_stack.len() + self.closure_call_stack.len() >= MAX_SUMMARY_CALL_DEPTH
        {
            self.hit_cycle_or_limit = true;
            let mut acc = FlowVal::public();
            for (_, v) in &arg_vals {
                acc = FlowVal::join(&acc, v);
            }
            for v in def.captured_env.labels.values() {
                if v.label() == Label::Secret {
                    acc = FlowVal::join(&acc, v);
                }
            }
            if acc.label() == Label::Secret || pc.is_secret() {
                let origin = acc
                    .secret_origin()
                    .or(pc.origin)
                    .map(str::to_string);
                if self.emit_effects {
                    let proto_name = self
                        .active_protocol
                        .clone()
                        .unwrap_or_else(|| "<lambda>".to_string());
                    self.findings_push_leak(
                        &proto_name,
                        "call(<lambda>)",
                        origin.clone().unwrap_or_else(|| "<lambda>".to_string()),
                        origin.clone(),
                        self.current_span,
                    );
                }
                let apc = OwnedPc {
                    label: Label::Secret,
                    origin,
                };
                self.call_term_pc = Some(join_opt_pc(self.call_term_pc.as_ref(), &apc));
            }
            return acc.apply_pc(pc.label, pc.origin);
        }

        let mut callee_env = def.captured_env;
        callee_env
            .spent_masks
            .extend(caller_spent_masks.iter().cloned());
        callee_env
            .spent_masks
            .extend(self.stmt_consumed_masks.iter().cloned());
        let mut used_arg = vec![false; arg_vals.len()];
        let mut assigned_param: Vec<Option<FlowVal>> = vec![None; def.params.len()];
        for (idx, p) in def.params.iter().enumerate() {
            if let Some((ai, (_, v))) = arg_vals.iter().enumerate().find(|(ai, (name, _))| {
                !used_arg[*ai] && name.as_deref() == Some(p.name.as_str())
            }) {
                used_arg[ai] = true;
                assigned_param[idx] = Some(v.clone());
            }
        }
        let pos_indices: Vec<usize> = arg_vals
            .iter()
            .enumerate()
            .filter(|(ai, (name, _))| !used_arg[*ai] && name.is_none())
            .map(|(ai, _)| ai)
            .collect();
        let mut pos_iter = pos_indices.into_iter();
        for slot in &mut assigned_param {
            if slot.is_none() {
                if let Some(ai) = pos_iter.next() {
                    used_arg[ai] = true;
                    *slot = Some(arg_vals[ai].1.clone());
                }
            }
        }
        let mut fallback_secret_origin: Option<String> = None;
        for (p, slot) in def.params.iter().zip(assigned_param.into_iter()) {
            let bound = slot.unwrap_or_else(|| {
                if let Some(ty) = &p.ty {
                    let mut fvis = BTreeSet::new();
                    let tv = self.flow_val_for_type(ty, &p.name, &def.module_scope, &mut fvis);
                    if is_secret_name(&p.name) && tv.label() != Label::Secret {
                        FlowVal::secret(Some(p.name.clone()))
                    } else {
                        tv
                    }
                } else if is_secret_name(&p.name) {
                    FlowVal::secret(Some(p.name.clone()))
                } else {
                    FlowVal::public()
                }
            });
            if fallback_secret_origin.is_none() {
                if let Some(orig) = bound.secret_origin() {
                    fallback_secret_origin = Some(orig.to_string());
                }
            }
            callee_env.set_overwrite(&p.name, bound);
            self.mark_param_metadata(p, &def.module_scope, &mut callee_env);
        }
        let mut extra_taint = FlowVal::public();
        for (ai, (_, v)) in arg_vals.iter().enumerate() {
            if !used_arg[ai] {
                extra_taint = FlowVal::join(&extra_taint, v);
            }
        }

        let prev_module = std::mem::replace(&mut self.module_stack, def.module_scope);
        let prev_ret = self.return_acc.take();
        let prev_consumed = std::mem::take(&mut self.stmt_consumed_masks);
        let prev_term = self.call_term_pc.take();
        if let Some(cid) = closure_id {
            self.closure_call_stack.push(cid);
        }
        let proto_name = self
            .active_protocol
            .clone()
            .unwrap_or_else(|| "<lambda>".to_string());

        let (raw_ret, callee_abort_pc) = match def.body {
            LambdaBody::Expr(e) => {
                let rv = self.eval_expr_val(&e.node, &callee_env, pc);
                let ct = self.call_term_pc.take();
                (rv, ct)
            }
            LambdaBody::Block(stmts) => {
                let body_out = self.visit_stmts(&proto_name, None, &stmts, &mut callee_env, pc);
                let ct = self.call_term_pc.take();
                let mut apc = body_out.abort_pc;
                if let Some(c) = ct {
                    apc = Some(join_opt_pc(apc.as_ref(), &c));
                }
                let prev_emit = self.emit_effects;
                self.emit_effects = false;
                self.eval_tail_stmt_return(&stmts, &callee_env, pc);
                self.emit_effects = prev_emit;
                let rv = self.return_acc.take().unwrap_or_else(FlowVal::public);
                (rv, apc)
            }
        };

        let delta_consumed: Vec<String> = self
            .stmt_consumed_masks
            .iter()
            .chain(callee_env.spent_masks.iter())
            .filter(|m| tracked_masks.contains(*m))
            .cloned()
            .collect();

        if closure_id.is_some() {
            self.closure_call_stack.pop();
        }
        self.return_acc = prev_ret;
        self.stmt_consumed_masks = prev_consumed;
        self.stmt_consumed_masks.extend(delta_consumed);
        self.call_term_pc = prev_term;
        self.module_stack = prev_module;

        if let Some(apc) = callee_abort_pc {
            if apc.is_secret() {
                let retargeted = OwnedPc {
                    label: Label::Secret,
                    origin: apc.origin.or(fallback_secret_origin),
                };
                self.call_term_pc = Some(join_opt_pc(self.call_term_pc.as_ref(), &retargeted));
            }
        }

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
        let arg_vals: Vec<(Option<String>, FlowVal)> = args
            .iter()
            .map(|a| {
                (
                    a.name.clone(),
                    self.eval_expr_val(&a.value.node, caller_env, pc),
                )
            })
            .collect();
        self.eval_user_fn_call_with_vals(fn_key, &arg_vals, caller_env, pc)
    }

    fn eval_user_fn_call_with_vals(
        &mut self,
        fn_key: &str,
        arg_vals: &[(Option<String>, FlowVal)],
        caller_env: &ScopeEnv,
        pc: PcState<'_>,
    ) -> FlowVal {
        let mut caller_arg_masks = BTreeSet::new();
        for (_, v) in arg_vals {
            v.any_mask_id_in_tree(&mut caller_arg_masks);
        }

        // Cycle or recursion-depth overflow: fail closed on may-sink / may-abort
        // and conservatively propagate all argument taint.
        if self.call_stack.iter().any(|k| k == fn_key)
            || self.call_stack.len() + self.closure_call_stack.len() >= MAX_SUMMARY_CALL_DEPTH
        {
            self.hit_cycle_or_limit = true;
            let mut acc = FlowVal::public();
            for (_, v) in arg_vals {
                acc = FlowVal::join(&acc, v);
            }
            let secret_origin = acc
                .secret_origin()
                .or(pc.origin)
                .map(str::to_string);
            let is_secret_ctx = acc.label() == Label::Secret || pc.is_secret();
            if is_secret_ctx {
                if self.fn_may_sink.contains(fn_key) && self.emit_effects {
                    let proto_name = self
                        .active_protocol
                        .clone()
                        .unwrap_or_else(|| fn_key.to_string());
                    self.findings_push_leak(
                        &proto_name,
                        &format!("call({fn_key})"),
                        secret_origin.clone().unwrap_or_else(|| fn_key.to_string()),
                        secret_origin.clone(),
                        self.current_span,
                    );
                }
                if self.fn_may_abort.contains(fn_key) {
                    let apc = OwnedPc {
                        label: Label::Secret,
                        origin: secret_origin,
                    };
                    self.call_term_pc = Some(join_opt_pc(self.call_term_pc.as_ref(), &apc));
                }
            }
            return acc.apply_pc(pc.label, pc.origin);
        }

        let Some(def) = self.user_fns.get(fn_key).cloned() else {
            let mut acc = FlowVal::public();
            for (_, v) in arg_vals {
                acc = FlowVal::join(&acc, v);
            }
            return acc.apply_pc(pc.label, pc.origin);
        };

        let mut callee_env = ScopeEnv::default();
        callee_env.spent_masks.extend(caller_env.spent_masks.iter().cloned());
        callee_env.spent_masks.extend(self.stmt_consumed_masks.iter().cloned());

        let mut used_arg = vec![false; arg_vals.len()];
        let mut arg_cache_keys = Vec::with_capacity(def.params.len());
        let mut fallback_secret_origin: Option<String> = None;
        let mut has_callable_arg = false;
        let has_mask_arg = !caller_arg_masks.is_empty();

        // First pass: named args.
        let mut assigned_param: Vec<Option<FlowVal>> = vec![None; def.params.len()];
        for (idx, p) in def.params.iter().enumerate() {
            if let Some((ai, (_, v))) = arg_vals.iter().enumerate().find(|(ai, (name, _))| {
                !used_arg[*ai] && name.as_deref() == Some(p.name.as_str())
            }) {
                used_arg[ai] = true;
                assigned_param[idx] = Some(v.clone());
            }
        }
        // Second pass: positional args.
        let pos_indices: Vec<usize> = arg_vals
            .iter()
            .enumerate()
            .filter(|(ai, (name, _))| !used_arg[*ai] && name.is_none())
            .map(|(ai, _)| ai)
            .collect();
        let mut pos_iter = pos_indices.into_iter();
        for slot in &mut assigned_param {
            if slot.is_none() {
                if let Some(ai) = pos_iter.next() {
                    used_arg[ai] = true;
                    *slot = Some(arg_vals[ai].1.clone());
                }
            }
        }

        for (p, slot) in def.params.iter().zip(assigned_param.into_iter()) {
            let bound = slot.unwrap_or_else(|| {
                if let Some(ty) = &p.ty {
                    let mut fvis = BTreeSet::new();
                    let tv = self.flow_val_for_type(ty, &p.name, &def.module_scope, &mut fvis);
                    if is_secret_name(&p.name) && tv.label() != Label::Secret {
                        FlowVal::secret(Some(p.name.clone()))
                    } else {
                        tv
                    }
                } else if is_secret_name(&p.name) {
                    FlowVal::secret(Some(p.name.clone()))
                } else {
                    FlowVal::public()
                }
            });
            if bound.has_callable() {
                has_callable_arg = true;
            }
            if fallback_secret_origin.is_none() {
                if let Some(orig) = bound.secret_origin() {
                    fallback_secret_origin = Some(orig.to_string());
                }
            }
            arg_cache_keys.push(bound.cache_key());
            callee_env.set_overwrite(&p.name, bound);
            self.mark_param_metadata(p, &def.module_scope, &mut callee_env);
        }

        let mut extra_taint = FlowVal::public();
        for (ai, (_, v)) in arg_vals.iter().enumerate() {
            if !used_arg[ai] {
                extra_taint = FlowVal::join(&extra_taint, v);
            }
        }

        // Bypass summary cache when effects/aborts may fire, when callables or fresh
        // masks are passed, or when a cached value might carry fresh masks/closures.
        let must_execute_effects = (self.emit_effects && self.fn_may_sink.contains(fn_key))
            || self.fn_may_abort.contains(fn_key);
        let cache_key = (fn_key.to_string(), arg_cache_keys);
        let raw_ret = if !must_execute_effects && !has_callable_arg && !has_mask_arg {
            if let Some(cached) = self.summary_cache.get(&cache_key) {
                retarget_secret_origin(cached, fallback_secret_origin.as_deref())
            } else {
                self.execute_user_fn_body(
                    fn_key,
                    def,
                    &mut callee_env,
                    pc,
                    cache_key,
                    has_callable_arg,
                    has_mask_arg,
                    &caller_arg_masks,
                    fallback_secret_origin.as_deref(),
                )
            }
        } else {
            self.execute_user_fn_body(
                fn_key,
                def,
                &mut callee_env,
                pc,
                cache_key,
                has_callable_arg,
                has_mask_arg,
                &caller_arg_masks,
                fallback_secret_origin.as_deref(),
            )
        };

        let combined = if extra_taint.label() == Label::Secret {
            FlowVal::join(&raw_ret, &extra_taint)
        } else {
            raw_ret
        };
        combined.apply_pc(pc.label, pc.origin)
    }

    #[allow(clippy::too_many_arguments)]
    fn execute_user_fn_body(
        &mut self,
        fn_key: &str,
        def: UserFnDef,
        callee_env: &mut ScopeEnv,
        pc: PcState<'_>,
        cache_key: (String, Vec<LabelKey>),
        has_callable_arg: bool,
        has_mask_arg: bool,
        caller_arg_masks: &BTreeSet<String>,
        fallback_secret_origin: Option<&str>,
    ) -> FlowVal {
        let prev_module = std::mem::replace(&mut self.module_stack, def.module_scope);
        let prev_ret = self.return_acc.take();
        let prev_cycle = self.hit_cycle_or_limit;
        let prev_consumed = std::mem::take(&mut self.stmt_consumed_masks);
        let prev_term = self.call_term_pc.take();
        self.hit_cycle_or_limit = false;
        self.call_stack.push(fn_key.to_string());
        let proto_name = self
            .active_protocol
            .clone()
            .unwrap_or_else(|| fn_key.to_string());

        let call_pc = if (self.emit_effects && self.fn_may_sink.contains(fn_key))
            || self.fn_may_abort.contains(fn_key)
        {
            pc
        } else {
            PcState::PUBLIC
        };
        let body_out = self.visit_stmts(&proto_name, None, &def.body, callee_env, call_pc);
        let inner_abort = self.call_term_pc.take();
        let mut out_abort_pc = body_out.abort_pc;
        if let Some(ia) = inner_abort {
            out_abort_pc = Some(join_opt_pc(out_abort_pc.as_ref(), &ia));
        }

        let prev_emit = self.emit_effects;
        self.emit_effects = false;
        self.eval_tail_stmt_return(&def.body, callee_env, call_pc);
        self.emit_effects = prev_emit;

        let delta_consumed: Vec<String> = self
            .stmt_consumed_masks
            .iter()
            .chain(callee_env.spent_masks.iter())
            .filter(|m| caller_arg_masks.contains(*m))
            .cloned()
            .collect();

        self.call_stack.pop();
        let hit_cycle = self.hit_cycle_or_limit;
        let ret = self.return_acc.take().unwrap_or_else(FlowVal::public);
        self.return_acc = prev_ret;
        self.hit_cycle_or_limit = prev_cycle || hit_cycle;
        self.stmt_consumed_masks = prev_consumed;
        self.stmt_consumed_masks.extend(delta_consumed);
        self.call_term_pc = prev_term;
        self.module_stack = prev_module;

        if let Some(apc) = out_abort_pc {
            if apc.is_secret() {
                let retargeted = OwnedPc {
                    label: Label::Secret,
                    origin: apc
                        .origin
                        .or_else(|| fallback_secret_origin.map(str::to_string)),
                };
                self.call_term_pc = Some(join_opt_pc(self.call_term_pc.as_ref(), &retargeted));
            }
        }

        let mut ret_masks = BTreeSet::new();
        ret.any_mask_id_in_tree(&mut ret_masks);
        let has_abort = self.fn_may_abort.contains(fn_key);
        let has_ret_closure = !ret.closures.is_empty();
        // Only cache pure summaries without cycles, secret pc, callables, fresh masks, or aborts.
        if !hit_cycle
            && !call_pc.is_secret()
            && !has_callable_arg
            && !has_mask_arg
            && ret_masks.is_empty()
            && !has_ret_closure
            && !has_abort
        {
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
            Expr::Int(0) => FlowVal::public_const(true),
            Expr::Int(_) | Expr::BigInt(_) | Expr::Float(_) | Expr::Bool(_) | Expr::Str(_)
            | Expr::Bits { .. } | Expr::HexBytes(_) => {
                FlowVal::public_const(is_zero_expr(expr))
            }

            Expr::Ident(name) => {
                let scope = self.module_stack.clone();
                if let Some(existing) = env.get(name) {
                    if let Some(mid) = &existing.mask_id {
                        self.expr_read_masks.insert(mid.clone());
                    }
                    existing.clone()
                } else if let Some((ckey, cty, cexpr, cscope)) =
                    self.resolve_const_def(name, &scope)
                {
                    if self.const_eval_stack.insert(ckey.clone()) {
                        let prev_mod = std::mem::replace(&mut self.module_stack, cscope.clone());
                        let prev_emit = self.emit_effects;
                        self.emit_effects = false;
                        let empty = ScopeEnv::default();
                        let mut cval = self.eval_expr_val(&cexpr, &empty, PcState::PUBLIC);
                        self.emit_effects = prev_emit;
                        self.module_stack = prev_mod;
                        self.const_eval_stack.remove(&ckey);
                        cval.is_known_constant = true;
                        cval.is_known_zero |= is_zero_expr(&cexpr);
                        if let Some(ty) = cty {
                            let mut fvis = BTreeSet::new();
                            if self.is_secret_type_resolved(&ty, &cscope, &mut fvis) {
                                cval = FlowVal::secret(Some(name.clone()));
                                cval.is_known_constant = true;
                            }
                        }
                        cval
                    } else {
                        FlowVal::public_const(false)
                    }
                } else if let Some(fn_key) =
                    self.resolve_user_fn(&Expr::Ident(name.clone()), env, &scope)
                {
                    FlowVal::with_fn_ref(fn_key)
                } else if is_secret_name(name) {
                    if self.emit_effects {
                        self.secret_vars.insert(name.clone());
                    }
                    FlowVal::secret(Some(name.clone()))
                } else {
                    FlowVal::public()
                }
            }

            Expr::Call {
                callee,
                using,
                args,
            } => {
                // Always evaluate `using` expressions under the caller's pc with effects enabled.
                let mut using_taint = FlowVal::public();
                for (_, u_expr) in using {
                    let uv = self.eval_expr_val(&u_expr.node, env, pc);
                    using_taint = FlowVal::join(&using_taint, &uv);
                }

                let scope = self.module_stack.clone();
                if let Expr::Lambda { params, body } = &callee.node {
                    let def = ClosureDef {
                        params: params.clone(),
                        body: body.clone(),
                        captured_env: env.clone(),
                        module_scope: scope,
                        fixpoint_epoch: if self.in_loop_fixpoint > 0 {
                            self.current_fixpoint_epoch
                        } else {
                            0
                        },
                    };
                    let rv = self.eval_closure_def(None, def, args, env, pc);
                    if using_taint.label() == Label::Secret {
                        FlowVal::join(&rv, &using_taint)
                    } else {
                        rv
                    }
                } else if let Expr::Ident(name) = &callee.node {
                    if env.locally_bound.contains(name) {
                        let callee_val = env.get(name).cloned().unwrap_or_else(FlowVal::public);
                        self.eval_dynamic_callee_call(callee_val, args, &using_taint, env, pc)
                    } else if let Some(fn_key) = self.resolve_user_fn(&callee.node, env, &scope) {
                        let rv = self.eval_user_fn_call(&fn_key, args, env, pc);
                        if using_taint.label() == Label::Secret {
                            FlowVal::join(&rv, &using_taint)
                        } else {
                            rv
                        }
                    } else if self.is_shadowed_by_user_def(&callee.node, env, &scope) {
                        let mut result = using_taint;
                        for a in args {
                            let av = self.eval_expr_val(&a.value.node, env, pc);
                            result = FlowVal::join(&result, &av);
                        }
                        result
                    } else if self.is_effective_declassify_callee(&callee.node, env, &scope) {
                        self.eval_declassify_call(args, &using_taint, env, pc)
                    } else if let Some((_, fields, sscope)) =
                        self.resolve_struct_def(&callee.node, env, &scope)
                    {
                        self.eval_struct_ctor(&fields, &sscope, args, &using_taint, env, pc)
                    } else if self.is_effective_xor_bytes_callee(&callee.node, env, &scope) {
                        let raw = callee_path(&callee.node);
                        let canon = self.canonicalize_path(&raw, env, &scope);
                        match resolve_call_args_aead_flex(&canon, args) {
                            Ok(resolved) if resolved.len() == 2 => {
                                let mv = self.eval_masked_binary(
                                    resolved[0],
                                    resolved[1],
                                    false,
                                    true,
                                    env,
                                    pc,
                                    &scope,
                                );
                                if using_taint.label() == Label::Secret {
                                    FlowVal::join(&mv, &using_taint)
                                } else {
                                    mv
                                }
                            }
                            _ => {
                                let mut result = using_taint;
                                for a in args {
                                    let av = self.eval_expr_val(&a.value.node, env, pc);
                                    result = FlowVal::join(&result, &av);
                                }
                                result
                            }
                        }
                    } else if self.is_effective_hiding_callee(&callee.node, env, &scope) {
                        self.eval_hiding_call(&callee.node, args, &using_taint, env, pc, &scope)
                    } else {
                        let mut result = using_taint;
                        for a in args {
                            let av = self.eval_expr_val(&a.value.node, env, pc);
                            result = FlowVal::join(&result, &av);
                        }
                        result
                    }
                } else if let Expr::Field { .. } = &callee.node {
                    let raw = callee_path(&callee.node);
                    let root = raw.split('.').next().unwrap_or(&raw);
                    if raw.is_empty()
                        || (env.locally_bound.contains(root)
                            && !env.trusted_crypto_owners.contains(root))
                    {
                        let callee_val = self.eval_expr_val(&callee.node, env, pc);
                        self.eval_dynamic_callee_call(callee_val, args, &using_taint, env, pc)
                    } else if let Some(fn_key) = self.resolve_user_fn(&callee.node, env, &scope) {
                        let rv = self.eval_user_fn_call(&fn_key, args, env, pc);
                        if using_taint.label() == Label::Secret {
                            FlowVal::join(&rv, &using_taint)
                        } else {
                            rv
                        }
                    } else if self.is_shadowed_by_user_def(&callee.node, env, &scope) {
                        let mut result = using_taint;
                        for a in args {
                            let av = self.eval_expr_val(&a.value.node, env, pc);
                            result = FlowVal::join(&result, &av);
                        }
                        result
                    } else if let Some((_, fields, sscope)) =
                        self.resolve_struct_def(&callee.node, env, &scope)
                    {
                        self.eval_struct_ctor(&fields, &sscope, args, &using_taint, env, pc)
                    } else if self.is_effective_xor_bytes_callee(&callee.node, env, &scope) {
                        let canon = self.canonicalize_path(&raw, env, &scope);
                        match resolve_call_args_aead_flex(&canon, args) {
                            Ok(resolved) if resolved.len() == 2 => {
                                let mv = self.eval_masked_binary(
                                    resolved[0],
                                    resolved[1],
                                    false,
                                    true,
                                    env,
                                    pc,
                                    &scope,
                                );
                                if using_taint.label() == Label::Secret {
                                    FlowVal::join(&mv, &using_taint)
                                } else {
                                    mv
                                }
                            }
                            _ => {
                                let mut result = using_taint;
                                for a in args {
                                    let av = self.eval_expr_val(&a.value.node, env, pc);
                                    result = FlowVal::join(&result, &av);
                                }
                                result
                            }
                        }
                    } else if self.is_effective_hiding_callee(&callee.node, env, &scope) {
                        self.eval_hiding_call(&callee.node, args, &using_taint, env, pc, &scope)
                    } else {
                        let mut result = using_taint;
                        for a in args {
                            let av = self.eval_expr_val(&a.value.node, env, pc);
                            result = FlowVal::join(&result, &av);
                        }
                        result
                    }
                } else {
                    // Fallback for `make_lam(sk)()`, `t[0](s)`, `(if c then f else g)(s)`, etc.
                    let callee_val = self.eval_expr_val(&callee.node, env, pc);
                    self.eval_dynamic_callee_call(callee_val, args, &using_taint, env, pc)
                }
            }

            Expr::Binary { op, lhs, rhs } => {
                let scope = self.module_stack.clone();
                if *op == BinOp::Pow {
                    let lv = self.eval_expr_val(&lhs.node, env, pc);
                    let rv = self.eval_expr_val(&rhs.node, env, pc);
                    if lv.label() != Label::Secret
                        && self.is_verified_pow_generator(&lhs.node, env)
                        && !rv.is_narrowed
                        && is_full_domain_scalar_exponent_in_env(&rhs.node, &rv, env)
                    {
                        FlowVal::public()
                    } else {
                        let mut res = FlowVal::join(&lv, &rv);
                        res.mask_id = None;
                        res.is_verified_generator = false;
                        res
                    }
                } else if *op == BinOp::Mul {
                    let lv = self.eval_expr_val(&lhs.node, env, pc);
                    let rv = self.eval_expr_val(&rhs.node, env, pc);
                    if (lv.label() != Label::Secret
                        && self.is_verified_mul_generator(&lhs.node, env)
                        && !rv.is_narrowed
                        && is_full_domain_scalar_exponent_in_env(&rhs.node, &rv, env))
                        || (rv.label() != Label::Secret
                            && self.is_verified_mul_generator(&rhs.node, env)
                            && !lv.is_narrowed
                            && is_full_domain_scalar_exponent_in_env(&lhs.node, &lv, env))
                    {
                        FlowVal::public()
                    } else {
                        let mut res = FlowVal::join(&lv, &rv);
                        res.is_known_zero = lv.is_known_zero || rv.is_known_zero;
                        res.is_known_constant = lv.is_known_constant && rv.is_known_constant;
                        res.mask_id = None;
                        res.is_verified_generator = false;
                        res
                    }
                } else if *op == BinOp::Xor {
                    let mut res = self.eval_masked_binary(
                        &lhs.node, &rhs.node, false, true, env, pc, &scope,
                    );
                    if is_pure_deterministic_expr(&lhs.node) && lhs.node == rhs.node {
                        res.is_known_zero = true;
                    }
                    res
                } else if matches!(op, BinOp::Add | BinOp::Sub) {
                    let is_sub = *op == BinOp::Sub;
                    let mut res = self.eval_masked_binary(
                        &lhs.node, &rhs.node, true, is_sub, env, pc, &scope,
                    );
                    if is_sub
                        && is_pure_deterministic_expr(&lhs.node)
                        && lhs.node == rhs.node
                    {
                        res.is_known_zero = true;
                    }
                    res
                } else if matches!(op, BinOp::And | BinOp::Or | BinOp::Implies) {
                    let l = self.eval_expr_val(&lhs.node, env, pc);
                    let rhs_pc = join_pc(pc, &l, &lhs.node, env);
                    let r = self.eval_expr_val(&rhs.node, env, rhs_pc.as_ref());
                    let mut res = FlowVal::join(&l, &r);
                    res.mask_id = None;
                    res.is_verified_generator = false;
                    res.is_known_zero = false;
                    res.is_known_constant = l.is_known_constant && r.is_known_constant;
                    if res.label() == Label::Secret {
                        res.is_narrowed = true;
                    }
                    res
                } else if is_narrowing_binop(*op) {
                    let l = self.eval_expr_val(&lhs.node, env, pc);
                    let r = self.eval_expr_val(&rhs.node, env, pc);
                    let mut res = FlowVal::join(&l, &r);
                    res.mask_id = None;
                    res.is_verified_generator = false;
                    res.is_known_constant = l.is_known_constant && r.is_known_constant;
                    res.is_known_zero = match op {
                        BinOp::BitAnd => l.is_known_zero || r.is_known_zero,
                        BinOp::Mod => {
                            l.is_known_zero
                                || matches!(&rhs.node, Expr::Int(1))
                                || matches!(&rhs.node, Expr::BigInt(s) if s.trim() == "1")
                        }
                        _ => false,
                    };
                    if res.label() == Label::Secret {
                        res.is_narrowed = true;
                    }
                    res
                } else {
                    let l = self.eval_expr_val(&lhs.node, env, pc);
                    let r = self.eval_expr_val(&rhs.node, env, pc);
                    let mut res = FlowVal::join(&l, &r);
                    res.mask_id = None;
                    res.is_verified_generator = false;
                    res.is_known_constant = l.is_known_constant && r.is_known_constant;
                    res
                }
            }

            Expr::Unary { op, expr: inner } => {
                let mut v = self.eval_expr_val(&inner.node, env, pc);
                v.is_verified_generator = false;
                if matches!(op, UnaryOp::Not | UnaryOp::BitNot) {
                    v.mask_id = None;
                    if v.label() == Label::Secret {
                        v.is_narrowed = true;
                    }
                    v.is_known_zero = false;
                } else if matches!(op, UnaryOp::Inv) {
                    v.mask_id = None;
                }
                v
            }

            Expr::Field { base, field } => {
                let scope = self.module_stack.clone();
                let raw = callee_path(expr);
                let root = raw.split('.').next().unwrap_or(&raw);
                if !raw.is_empty() && !env.locally_bound.contains(root) {
                    if let Some(fn_key) = self.resolve_user_fn(expr, env, &scope) {
                        return FlowVal::with_fn_ref(fn_key).apply_pc(pc.label, pc.origin);
                    }
                }
                let base_val = self.eval_expr_val(&base.node, env, pc);
                match &base_val.kind {
                    FlowKind::Record(fields) => fields
                        .get(field)
                        .cloned()
                        .unwrap_or_else(|| base_val.as_scalar()),
                    FlowKind::Tuple(elems) => {
                        if let Ok(idx) = field.parse::<usize>() {
                            elems.get(idx).cloned().unwrap_or_else(|| base_val.as_scalar())
                        } else {
                            base_val.as_scalar()
                        }
                    }
                    FlowKind::Scalar(..) => {
                        let mut v = base_val.clone();
                        v.mask_id = None;
                        v.is_verified_generator = self.is_verified_pow_generator(expr, env);
                        v
                    }
                }
            }

            Expr::Index { base, index } => {
                let base_val = self.eval_expr_val(&base.node, env, pc);
                let idx_val = self.eval_expr_val(&index.node, env, pc);
                let projected = match (&base_val.kind, &index.node) {
                    (FlowKind::Tuple(elems), Expr::Int(i)) if *i >= 0 => {
                        elems.get(*i as usize).cloned().unwrap_or_else(|| base_val.as_scalar())
                    }
                    (FlowKind::Record(fields), Expr::Str(k)) => {
                        fields.get(k).cloned().unwrap_or_else(|| base_val.as_scalar())
                    }
                    (FlowKind::Record(fields), Expr::Int(i)) => fields
                        .get(&i.to_string())
                        .cloned()
                        .unwrap_or_else(|| base_val.as_scalar()),
                    _ => {
                        let mut v = base_val.as_scalar();
                        if v.label() == Label::Secret {
                            v.is_narrowed = true;
                        }
                        v
                    }
                };
                if idx_val.label() == Label::Secret {
                    let mut joined = FlowVal::join(&projected, &idx_val.as_scalar());
                    joined.is_narrowed = true;
                    joined
                } else {
                    projected
                }
            }

            Expr::Slice { base, start, end } => {
                let mut acc = self.eval_expr_val(&base.node, env, pc).as_scalar();
                if let Some(s) = start {
                    let sv = self.eval_expr_val(&s.node, env, pc).as_scalar();
                    acc = FlowVal::join(&acc, &sv);
                }
                if let Some(e) = end {
                    let ev = self.eval_expr_val(&e.node, env, pc).as_scalar();
                    acc = FlowVal::join(&acc, &ev);
                }
                acc.mask_id = None;
                acc.is_verified_generator = false;
                if acc.label() == Label::Secret {
                    acc.is_narrowed = true;
                }
                acc
            }

            Expr::Tuple(items) => {
                let elems: Vec<FlowVal> = items
                    .iter()
                    .map(|item| self.eval_expr_val(&item.node, env, pc))
                    .collect();
                let is_const = elems.iter().all(|e| e.is_known_constant);
                let mut t = FlowVal::tuple(elems);
                t.is_known_constant = is_const;
                t
            }

            Expr::List(items) | Expr::Set(items) => {
                let mut result = FlowVal::public();
                let mut all_const = true;
                for item in items {
                    let iv = self.eval_expr_val(&item.node, env, pc);
                    all_const &= iv.is_known_constant;
                    result = FlowVal::join(&result, &iv.as_scalar());
                }
                result.mask_id = None;
                result.is_verified_generator = false;
                result.is_known_constant = all_const;
                result
            }

            Expr::Map(entries) => {
                let mut fields = BTreeMap::new();
                let mut all_static = true;
                let mut all_const = true;
                let mut flat = FlowVal::public();
                for (k, v) in entries {
                    let kv = self.eval_expr_val(&k.node, env, pc);
                    let vv = self.eval_expr_val(&v.node, env, pc);
                    all_const &= kv.is_known_constant && vv.is_known_constant;
                    flat = FlowVal::join(&flat, &FlowVal::join(&kv.as_scalar(), &vv.as_scalar()));
                    if all_static && kv.label() != Label::Secret {
                        match &k.node {
                            Expr::Str(s) => {
                                fields.insert(s.clone(), vv);
                            }
                            Expr::Int(i) => {
                                fields.insert(i.to_string(), vv);
                            }
                            _ => {
                                all_static = false;
                            }
                        }
                    } else {
                        all_static = false;
                    }
                }
                if all_static && !entries.is_empty() {
                    let mut rec = FlowVal::record(fields);
                    rec.is_known_constant = all_const;
                    rec
                } else {
                    flat.mask_id = None;
                    flat.is_verified_generator = false;
                    flat.is_known_constant = all_const;
                    flat
                }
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
                FlowVal::join(&sv.as_scalar(), &ev.as_scalar())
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
                // Keep `emit_effects` enabled so sinks inside comprehension elem/filter fire!
                self.bind_pattern_val(var, &elem_bind, &mut comp_env, comp_pc.as_ref(), true);
                if let Some(f) = filter {
                    let fv = self.eval_expr_val(&f.node, &comp_env, comp_pc.as_ref());
                    comp_pc = join_pc(comp_pc.as_ref(), &fv, &f.node, &comp_env);
                }
                let ev = self.eval_expr_val(&elem.node, &comp_env, comp_pc.as_ref());
                ev.as_scalar()
            }

            Expr::Lambda { params, body } => {
                let cid = self.intern_closure(ClosureDef {
                    params: params.clone(),
                    body: body.clone(),
                    captured_env: env.clone(),
                    module_scope: self.module_stack.clone(),
                    fixpoint_epoch: if self.in_loop_fixpoint > 0 {
                        self.current_fixpoint_epoch
                    } else {
                        0
                    },
                });
                let mut lam_env = env.clone();
                for p in params {
                    lam_env.set_overwrite(p.name.clone(), FlowVal::public());
                    self.mark_param_metadata(p, &self.module_stack.clone(), &mut lam_env);
                }
                let prev_emit = self.emit_effects;
                let prev_consumed = std::mem::take(&mut self.stmt_consumed_masks);
                let prev_term = self.call_term_pc.take();
                self.emit_effects = false;
                let body_val = match body {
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
                self.call_term_pc = prev_term;
                self.stmt_consumed_masks = prev_consumed;
                self.emit_effects = prev_emit;
                let mut res = body_val.with_label_only(
                    body_val.label(),
                    match body_val.label() {
                        Label::Secret => body_val.secret_origin().map(str::to_string),
                        Label::Declassified => body_val.any_origin().map(str::to_string),
                        Label::Public => None,
                    },
                );
                res.closures.insert(cid);
                res
            }

            Expr::Card(inner) | Expr::Prob(inner) => {
                let _ = self.eval_expr_val(&inner.node, env, pc);
                FlowVal::public()
            }

            Expr::Realizes { proto, func } => {
                let _ = self.eval_expr_val(&proto.node, env, pc);
                let _ = self.eval_expr_val(&func.node, env, pc);
                FlowVal::public()
            }

            Expr::Indiff {
                construction,
                ideal,
                simulator,
            } => {
                let _ = self.eval_expr_val(&construction.node, env, pc);
                let _ = self.eval_expr_val(&ideal.node, env, pc);
                if let Some(sim) = simulator {
                    let _ = self.eval_expr_val(&sim.node, env, pc);
                }
                FlowVal::public()
            }

            Expr::InlineSample(inner) => {
                let _ = self.eval_expr_val(&inner.node, env, pc);
                FlowVal::secret(None)
            }
        };
        val.apply_pc(pc.label, pc.origin)
    }

    fn eval_declassify_call(
        &mut self,
        args: &[CallArg],
        using_taint: &FlowVal,
        env: &ScopeEnv,
        pc: PcState<'_>,
    ) -> FlowVal {
        let mut origin = None;
        let mut fn_refs = BTreeSet::new();
        let mut closures = BTreeSet::new();
        // Always evaluate ALL arguments under caller's pc with effects enabled
        // BEFORE applying declassification to the return value.
        for a in args {
            let av = self.eval_expr_val(&a.value.node, env, pc);
            let (af, ac, _) = av.collect_collapsed_meta();
            fn_refs.extend(af);
            closures.extend(ac);
            if let Expr::Ident(id) = &a.value.node {
                if origin.is_none() {
                    origin = Some(id.clone());
                }
                if self.emit_effects && !pc.is_secret() {
                    self.declassified_vars.insert(id.clone());
                }
            }
        }
        let mut res = FlowVal::declassified(origin);
        res.fn_refs = fn_refs;
        res.closures = closures;
        if using_taint.label() == Label::Secret {
            FlowVal::join(&res, using_taint)
        } else {
            res
        }
    }

    fn eval_hiding_call(
        &mut self,
        callee: &Expr,
        args: &[CallArg],
        using_taint: &FlowVal,
        env: &ScopeEnv,
        pc: PcState<'_>,
        scope: &[String],
    ) -> FlowVal {
        // Always evaluate ALL arguments under caller's pc with effects enabled FIRST.
        let mut arg_vals = Vec::with_capacity(args.len());
        let mut joined = using_taint.clone();
        for a in args {
            let av = self.eval_expr_val(&a.value.node, env, pc);
            joined = FlowVal::join(&joined, &av.as_scalar());
            arg_vals.push(av);
        }
        if self.hiding_call_actually_hides(callee, args, &arg_vals, env, scope) {
            if using_taint.label() == Label::Secret {
                using_taint.clone()
            } else {
                FlowVal::public()
            }
        } else {
            joined.mask_id = None;
            joined.is_verified_generator = false;
            joined.is_known_constant = false;
            joined
        }
    }

    fn eval_struct_ctor(
        &mut self,
        fields: &[(String, TypeExpr)],
        struct_scope: &[String],
        args: &[CallArg],
        using_taint: &FlowVal,
        env: &ScopeEnv,
        pc: PcState<'_>,
    ) -> FlowVal {
        let mut field_vals = BTreeMap::new();
        let mut pos_idx = 0usize;
        for a in args {
            let av = self.eval_expr_val(&a.value.node, env, pc);
            if let Some(fname) = &a.name {
                field_vals.insert(fname.clone(), av);
            } else if let Some((fname, _)) = fields.get(pos_idx) {
                field_vals.insert(fname.clone(), av);
                pos_idx += 1;
            }
        }
        for (fname, fty) in fields {
            let mut fvis = BTreeSet::new();
            let field_secret = self.is_secret_type_resolved(fty, struct_scope, &mut fvis);
            if let Some(existing) = field_vals.get_mut(fname) {
                if field_secret && existing.label() == Label::Public {
                    *existing = FlowVal::secret(Some(fname.clone()));
                }
            } else if field_secret {
                field_vals.insert(fname.clone(), FlowVal::secret(Some(fname.clone())));
            } else {
                field_vals.insert(fname.clone(), FlowVal::public());
            }
        }
        let rec = FlowVal::record(field_vals);
        if using_taint.label() == Label::Secret {
            FlowVal::join(&rec, using_taint)
        } else {
            rec
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_masked_binary(
        &mut self,
        lhs: &Expr,
        rhs: &Expr,
        direct_only: bool,
        self_canceling: bool,
        env: &ScopeEnv,
        pc: PcState<'_>,
        scope: &[String],
    ) -> FlowVal {
        let prev_reads = std::mem::take(&mut self.expr_read_masks);
        let lhs_val = self.eval_expr_val(lhs, env, pc);
        let lhs_reads = std::mem::take(&mut self.expr_read_masks);
        let rhs_val = self.eval_expr_val(rhs, env, pc);
        let rhs_reads = std::mem::take(&mut self.expr_read_masks);
        self.expr_read_masks = prev_reads;
        self.expr_read_masks.extend(lhs_reads.iter().cloned());
        self.expr_read_masks.extend(rhs_reads.iter().cloned());

        let lhs_mask = if direct_only {
            self.direct_fresh_mask_id(lhs, &lhs_val, env)
        } else {
            self.find_fresh_mask_id(lhs, &lhs_val, env, scope)
        };
        let rhs_mask = if direct_only {
            self.direct_fresh_mask_id(rhs, &rhs_val, env)
        } else {
            self.find_fresh_mask_id(rhs, &rhs_val, env, scope)
        };

        let lhs_hides = lhs_mask.as_deref().is_some_and(|m| {
            rhs_val.label() == Label::Secret
                && !rhs_val.is_known_zero
                && !is_zero_expr_in_env(rhs, env)
                && !rhs_reads.contains(m)
                && !self.expr_references_mask(
                    rhs,
                    m,
                    env,
                    &mut BTreeSet::new(),
                    &mut BTreeSet::new(),
                    0,
                )
        });
        let rhs_hides = rhs_mask.as_deref().is_some_and(|m| {
            lhs_val.label() == Label::Secret
                && !lhs_val.is_known_zero
                && !is_zero_expr_in_env(lhs, env)
                && !lhs_reads.contains(m)
                && !self.expr_references_mask(
                    lhs,
                    m,
                    env,
                    &mut BTreeSet::new(),
                    &mut BTreeSet::new(),
                    0,
                )
        });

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
            let same_direct_mask = matches!(lhs, Expr::Ident(_))
                && matches!(rhs, Expr::Ident(_))
                && lhs_val.mask_id.is_some()
                && lhs_val.mask_id == rhs_val.mask_id;
            let mut joined = FlowVal::join(&lhs_val, &rhs_val);
            joined.mask_id = None;
            joined.is_verified_generator = false;
            joined.is_known_zero =
                (lhs_val.is_known_zero && rhs_val.is_known_zero)
                    || (self_canceling && same_direct_mask);
            joined.is_known_constant = lhs_val.is_known_constant && rhs_val.is_known_constant;
            joined
        }
    }

    fn direct_fresh_mask_id(&self, expr: &Expr, val: &FlowVal, env: &ScopeEnv) -> Option<String> {
        let Expr::Ident(_) = expr else {
            return None;
        };
        let mid = val.mask_id.as_ref()?;
        env.is_mask_active(mid, &self.stmt_consumed_masks)
            .then(|| mid.clone())
    }

    fn find_fresh_mask_id(
        &self,
        expr: &Expr,
        val: &FlowVal,
        env: &ScopeEnv,
        scope: &[String],
    ) -> Option<String> {
        if let Some(mid) = &val.mask_id {
            if env.is_mask_active(mid, &self.stmt_consumed_masks) {
                return Some(mid.clone());
            }
        }
        match expr {
            Expr::Unary { expr: inner, .. } => {
                self.find_fresh_mask_id_pure(&inner.node, env, scope)
            }
            Expr::Index { base, .. } | Expr::Slice { base, .. } | Expr::Field { base, .. } => {
                self.find_fresh_mask_id_pure(&base.node, env, scope)
            }
            Expr::Call { callee, args, .. } => {
                // Only unshadowed trusted hash/PRF/KDF/HMAC calls derive a valid OTP pad
                // from an active fresh mask (never `senc(r, 0)` or `H(0)`).
                let raw = callee_path(&callee.node);
                if raw.is_empty() || self.is_shadowed_by_user_def(&callee.node, env, scope) {
                    return None;
                }
                let canon = self.canonicalize_path(&raw, env, scope);
                if let Some((owner, _)) = canon.rsplit_once('.') {
                    if !self.is_trusted_qualified_owner(owner, env, scope) {
                        return None;
                    }
                }
                if is_otp_pad_deriver_path(&canon, &self.schemes) {
                    args.iter()
                        .find_map(|a| self.find_fresh_mask_id_pure(&a.value.node, env, scope))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn find_fresh_mask_id_pure(&self, expr: &Expr, env: &ScopeEnv, scope: &[String]) -> Option<String> {
        match expr {
            Expr::Ident(name) => {
                let mid = env.get(name)?.mask_id.as_ref()?;
                env.is_mask_active(mid, &self.stmt_consumed_masks)
                    .then(|| mid.clone())
            }
            Expr::Unary { expr: inner, .. } => self.find_fresh_mask_id_pure(&inner.node, env, scope),
            Expr::Index { base, .. } | Expr::Slice { base, .. } | Expr::Field { base, .. } => {
                self.find_fresh_mask_id_pure(&base.node, env, scope)
            }
            Expr::Call { callee, args, .. } => {
                let raw = callee_path(&callee.node);
                if raw.is_empty() || self.is_shadowed_by_user_def(&callee.node, env, scope) {
                    return None;
                }
                let canon = self.canonicalize_path(&raw, env, scope);
                if let Some((owner, _)) = canon.rsplit_once('.') {
                    if !self.is_trusted_qualified_owner(owner, env, scope) {
                        return None;
                    }
                }
                if is_otp_pad_deriver_path(&canon, &self.schemes) {
                    args.iter()
                        .find_map(|a| self.find_fresh_mask_id_pure(&a.value.node, env, scope))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// Recursively checks whether `expr` references the given fresh `mask_id`
    /// directly, via local aliases, through closure bodies/captures, or through
    /// resolved user-defined function bodies.
    fn expr_references_mask(
        &self,
        expr: &Expr,
        target_mask: &str,
        env: &ScopeEnv,
        visited_closures: &mut BTreeSet<usize>,
        visited_fns: &mut BTreeSet<String>,
        depth: usize,
    ) -> bool {
        if depth >= MAX_SUMMARY_CALL_DEPTH {
            return true;
        }
        match expr {
            Expr::Ident(name) => {
                if let Some(val) = env.get(name) {
                    let mut ids = BTreeSet::new();
                    val.any_mask_id_in_tree(&mut ids);
                    if ids.contains(target_mask) {
                        return true;
                    }
                }
                false
            }
            Expr::Unary { expr: inner, .. }
            | Expr::Card(inner)
            | Expr::Prob(inner)
            | Expr::InlineSample(inner) => self.expr_references_mask(
                &inner.node,
                target_mask,
                env,
                visited_closures,
                visited_fns,
                depth,
            ),
            Expr::Binary { lhs, rhs, .. } => {
                self.expr_references_mask(
                    &lhs.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                ) || self.expr_references_mask(
                    &rhs.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                )
            }
            Expr::Field { base, .. } => self.expr_references_mask(
                &base.node,
                target_mask,
                env,
                visited_closures,
                visited_fns,
                depth,
            ),
            Expr::Index { base, index } => {
                self.expr_references_mask(
                    &base.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                ) || self.expr_references_mask(
                    &index.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                )
            }
            Expr::Slice { base, start, end } => {
                self.expr_references_mask(
                    &base.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                ) || start.as_ref().is_some_and(|s| {
                    self.expr_references_mask(
                        &s.node,
                        target_mask,
                        env,
                        visited_closures,
                        visited_fns,
                        depth,
                    )
                }) || end.as_ref().is_some_and(|e| {
                    self.expr_references_mask(
                        &e.node,
                        target_mask,
                        env,
                        visited_closures,
                        visited_fns,
                        depth,
                    )
                })
            }
            Expr::Call {
                callee,
                using,
                args,
            } => {
                if using.iter().any(|(_, u)| {
                    self.expr_references_mask(
                        &u.node,
                        target_mask,
                        env,
                        visited_closures,
                        visited_fns,
                        depth,
                    )
                }) {
                    return true;
                }
                if args.iter().any(|a| {
                    self.expr_references_mask(
                        &a.value.node,
                        target_mask,
                        env,
                        visited_closures,
                        visited_fns,
                        depth,
                    )
                }) {
                    return true;
                }
                if self.expr_references_mask(
                    &callee.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                ) {
                    return true;
                }
                // Inspect closure definitions bound to callee identifier or field/tuple.
                if let Expr::Ident(name) = &callee.node {
                    if let Some(val) = env.get(name) {
                        for &cid in &val.closures {
                            if visited_closures.insert(cid) {
                                if let Some(cdef) = self.closure_defs.get(cid) {
                                    if self.closure_body_references_mask(
                                        cdef,
                                        target_mask,
                                        visited_closures,
                                        visited_fns,
                                        depth + 1,
                                    ) {
                                        return true;
                                    }
                                }
                            }
                        }
                        for fn_key in &val.fn_refs {
                            if visited_fns.insert(fn_key.clone()) {
                                if let Some(fdef) = self.user_fns.get(fn_key) {
                                    if self.stmts_reference_mask(
                                        &fdef.body,
                                        target_mask,
                                        env,
                                        visited_closures,
                                        visited_fns,
                                        depth + 1,
                                    ) {
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                }
                if let Some(fn_key) = self.resolve_user_fn(&callee.node, env, &self.module_stack) {
                    if visited_fns.insert(fn_key.clone()) {
                        if let Some(fdef) = self.user_fns.get(&fn_key) {
                            if self.stmts_reference_mask(
                                &fdef.body,
                                target_mask,
                                env,
                                visited_closures,
                                visited_fns,
                                depth + 1,
                            ) {
                                return true;
                            }
                        }
                    }
                }
                false
            }
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => xs.iter().any(|x| {
                self.expr_references_mask(
                    &x.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                )
            }),
            Expr::Map(entries) => entries.iter().any(|(k, v)| {
                self.expr_references_mask(
                    &k.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                ) || self.expr_references_mask(
                    &v.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                )
            }),
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                self.expr_references_mask(
                    &cond.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                ) || self.expr_references_mask(
                    &then_expr.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                ) || self.expr_references_mask(
                    &else_expr.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                )
            }
            Expr::Range { start, end, .. } => {
                self.expr_references_mask(
                    &start.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                ) || self.expr_references_mask(
                    &end.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                )
            }
            Expr::ListComp {
                elem, iter, filter, ..
            }
            | Expr::SetComp {
                elem, iter, filter, ..
            } => {
                self.expr_references_mask(
                    &elem.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                ) || self.expr_references_mask(
                    &iter.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                ) || filter.as_ref().is_some_and(|f| {
                    self.expr_references_mask(
                        &f.node,
                        target_mask,
                        env,
                        visited_closures,
                        visited_fns,
                        depth,
                    )
                })
            }
            Expr::Lambda { body, .. } => match body {
                LambdaBody::Expr(e) => self.expr_references_mask(
                    &e.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth + 1,
                ),
                LambdaBody::Block(stmts) => self.stmts_reference_mask(
                    stmts,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth + 1,
                ),
            },
            _ => false,
        }
    }

    fn closure_body_references_mask(
        &self,
        def: &ClosureDef,
        target_mask: &str,
        visited_closures: &mut BTreeSet<usize>,
        visited_fns: &mut BTreeSet<String>,
        depth: usize,
    ) -> bool {
        match &def.body {
            LambdaBody::Expr(e) => self.expr_references_mask(
                &e.node,
                target_mask,
                &def.captured_env,
                visited_closures,
                visited_fns,
                depth,
            ),
            LambdaBody::Block(stmts) => self.stmts_reference_mask(
                stmts,
                target_mask,
                &def.captured_env,
                visited_closures,
                visited_fns,
                depth,
            ),
        }
    }

    fn stmts_reference_mask(
        &self,
        stmts: &[Spanned<Stmt>],
        target_mask: &str,
        env: &ScopeEnv,
        visited_closures: &mut BTreeSet<usize>,
        visited_fns: &mut BTreeSet<String>,
        depth: usize,
    ) -> bool {
        if depth >= MAX_SUMMARY_CALL_DEPTH {
            return true;
        }
        stmts.iter().any(|s| match &s.node {
            Stmt::Assign { value, .. }
            | Stmt::Sample { dist: value, .. }
            | Stmt::Recv { source: value, .. }
            | Stmt::Output(value)
            | Stmt::Yield(value)
            | Stmt::StepRound { round: value }
            | Stmt::Expr(value)
            | Stmt::Return(Some(value))
            | Stmt::Break(Some(value)) => self.expr_references_mask(
                &value.node,
                target_mask,
                env,
                visited_closures,
                visited_fns,
                depth,
            ),
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => self.expr_references_mask(
                &cond.node,
                target_mask,
                env,
                visited_closures,
                visited_fns,
                depth,
            ),
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.expr_references_mask(
                    &cond.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                ) || self.stmts_reference_mask(
                    then_branch,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                ) || else_branch.as_ref().is_some_and(|eb| {
                    self.stmts_reference_mask(
                        eb,
                        target_mask,
                        env,
                        visited_closures,
                        visited_fns,
                        depth,
                    )
                })
            }
            Stmt::Match { scrutinee, arms } => {
                self.expr_references_mask(
                    &scrutinee.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                ) || arms.iter().any(|(_, b)| {
                    self.stmts_reference_mask(
                        b,
                        target_mask,
                        env,
                        visited_closures,
                        visited_fns,
                        depth,
                    )
                })
            }
            Stmt::For { iter, body, .. } => {
                self.expr_references_mask(
                    &iter.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                ) || self.stmts_reference_mask(
                    body,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                )
            }
            Stmt::While { cond, body, .. } => {
                self.expr_references_mask(
                    &cond.node,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                ) || self.stmts_reference_mask(
                    body,
                    target_mask,
                    env,
                    visited_closures,
                    visited_fns,
                    depth,
                )
            }
            Stmt::Loop { body } => self.stmts_reference_mask(
                body,
                target_mask,
                env,
                visited_closures,
                visited_fns,
                depth,
            ),
            _ => false,
        })
    }
}

// ---------------------------------------------------------------------------
// Free Helpers
// ---------------------------------------------------------------------------

fn contains_non_fn_entry_decl(decls: &[Spanned<TopDecl>]) -> bool {
    for item in decls {
        match &item.node {
            TopDecl::Protocol { .. }
            | TopDecl::Scheme { .. }
            | TopDecl::Game { .. }
            | TopDecl::Theorem { .. }
            | TopDecl::ZkTx { .. } => return true,
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Impl { body, .. } => {
                if contains_non_fn_entry_decl(body) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn collect_published_public_coins_in_proto(
    stmts: &[Spanned<ProtoStmt>],
    active_party: Option<&str>,
    out: &mut BTreeSet<(String, String)>,
) {
    for ps in stmts {
        match &ps.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                collect_published_public_coins_in_proto(body, active_party, out);
            }
            ProtoStmt::PartyBlock { party, body } => {
                collect_published_public_coins_in_stmts(body, Some(party.as_str()), out);
            }
            ProtoStmt::SendArrow { from, msg, .. } => {
                if is_verifier_party(from) {
                    collect_bare_challenge_idents(&msg.node, from, out);
                }
            }
            ProtoStmt::OnHandler { body, .. } => {
                collect_published_public_coins_in_stmts(body, active_party, out);
            }
            ProtoStmt::Stmt(s) => {
                collect_published_public_coins_in_stmt(s, active_party, out);
            }
            ProtoStmt::State(_) => {}
        }
    }
}

fn collect_published_public_coins_in_stmts(
    stmts: &[Spanned<Stmt>],
    active_party: Option<&str>,
    out: &mut BTreeSet<(String, String)>,
) {
    for s in stmts {
        collect_published_public_coins_in_stmt(&s.node, active_party, out);
    }
}

fn collect_published_public_coins_in_stmt(
    stmt: &Stmt,
    active_party: Option<&str>,
    out: &mut BTreeSet<(String, String)>,
) {
    match stmt {
        Stmt::Send { msg, .. } => {
            if let Some(p) = active_party {
                if is_verifier_party(p) {
                    collect_bare_challenge_idents(&msg.node, p, out);
                }
            }
        }
        Stmt::If {
            then_branch,
            else_branch,
            ..
        } => {
            collect_published_public_coins_in_stmts(then_branch, active_party, out);
            if let Some(eb) = else_branch {
                collect_published_public_coins_in_stmts(eb, active_party, out);
            }
        }
        Stmt::Match { arms, .. } => {
            for (_, b) in arms {
                collect_published_public_coins_in_stmts(b, active_party, out);
            }
        }
        Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
            collect_published_public_coins_in_stmts(body, active_party, out);
        }
        _ => {}
    }
}

fn collect_bare_challenge_idents(expr: &Expr, party: &str, out: &mut BTreeSet<(String, String)>) {
    match expr {
        Expr::Ident(name) if is_public_coin_challenge_name(name) => {
            out.insert((party.to_string(), name.clone()));
        }
        Expr::Tuple(elems) => {
            for e in elems {
                collect_bare_challenge_idents(&e.node, party, out);
            }
        }
        _ => {}
    }
}

fn is_verifier_party(party: &str) -> bool {
    matches!(party, "V" | "Verifier" | "verifier")
}

fn is_public_coin_challenge_name(var: &str) -> bool {
    matches!(
        var.to_ascii_lowercase().as_str(),
        "c" | "e" | "chal" | "challenge"
    )
}

fn collect_assigned_and_aborts_in_proto(
    stmts: &[Spanned<ProtoStmt>],
    assigned: &mut BTreeSet<String>,
    has_abort: &mut bool,
) {
    for ps in stmts {
        match &ps.node {
            ProtoStmt::State(entries) => {
                for (k, _) in entries {
                    assigned.insert(k.clone());
                }
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                collect_assigned_and_aborts_in_proto(body, assigned, has_abort);
            }
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                collect_assigned_and_aborts_in_stmts(body, assigned, has_abort);
            }
            ProtoStmt::Stmt(s) => collect_assigned_and_aborts_in_stmt(s, assigned, has_abort),
            ProtoStmt::SendArrow { .. } => {}
        }
    }
}

fn collect_assigned_and_aborts_in_stmts(
    stmts: &[Spanned<Stmt>],
    assigned: &mut BTreeSet<String>,
    has_abort: &mut bool,
) {
    for s in stmts {
        collect_assigned_and_aborts_in_stmt(&s.node, assigned, has_abort);
    }
}

fn collect_assigned_and_aborts_in_stmt(
    stmt: &Stmt,
    assigned: &mut BTreeSet<String>,
    has_abort: &mut bool,
) {
    match stmt {
        Stmt::Assign { pattern, .. }
        | Stmt::Sample { pattern, .. }
        | Stmt::Recv { pattern, .. } => {
            let mut ids = Vec::new();
            collect_pattern_idents(pattern, &mut ids);
            assigned.extend(ids);
        }
        Stmt::Abort(_) | Stmt::Verify { .. } | Stmt::Assert { .. } => {
            *has_abort = true;
        }
        Stmt::If {
            then_branch,
            else_branch,
            ..
        } => {
            collect_assigned_and_aborts_in_stmts(then_branch, assigned, has_abort);
            if let Some(eb) = else_branch {
                collect_assigned_and_aborts_in_stmts(eb, assigned, has_abort);
            }
        }
        Stmt::Match { arms, .. } => {
            for (_, b) in arms {
                collect_assigned_and_aborts_in_stmts(b, assigned, has_abort);
            }
        }
        Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
            collect_assigned_and_aborts_in_stmts(body, assigned, has_abort);
        }
        _ => {}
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
        None => next.clone(),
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
        .spent_masks
        .extend(branch.spent_masks.iter().cloned());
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
        .pk_crypto_owners
        .retain(|t| branch.pk_crypto_owners.contains(t));
    target
        .closures
        .retain(|k, v| branch.closures.get(k) == Some(v));
}

fn retarget_secret_origin(val: &FlowVal, origin: Option<&str>) -> FlowVal {
    let kind = match &val.kind {
        FlowKind::Scalar(Label::Secret, orig) => {
            FlowKind::Scalar(Label::Secret, origin.map(str::to_string).or_else(|| orig.clone()))
        }
        FlowKind::Tuple(elems) => FlowKind::Tuple(
            elems
                .iter()
                .map(|el| retarget_secret_origin(el, origin))
                .collect(),
        ),
        FlowKind::Record(fields) => FlowKind::Record(
            fields
                .iter()
                .map(|(k, v)| (k.clone(), retarget_secret_origin(v, origin)))
                .collect(),
        ),
        other => other.clone(),
    };
    FlowVal {
        kind,
        ..val.clone()
    }
}

fn pick_span(primary: Span, fallback: Span) -> Span {
    if primary != Span::default() {
        primary
    } else {
        fallback
    }
}

fn parse_scheme_kind_and_aead(raw: &str) -> Option<(SchemeKind, bool)> {
    match raw.trim().to_ascii_lowercase().as_str() {
        "aead" => Some((SchemeKind::SymEnc, true)),
        "symenc" => Some((SchemeKind::SymEnc, false)),
        "pke" => Some((SchemeKind::PKE, false)),
        "kem" => Some((SchemeKind::KEM, false)),
        "sig" => Some((SchemeKind::Sig, false)),
        "mac" => Some((SchemeKind::MAC, false)),
        "hash" => Some((SchemeKind::Hash, false)),
        "codec" => Some((SchemeKind::Codec, false)),
        "blockcipher" => Some((SchemeKind::BlockCipher, false)),
        "commitment" => Some((SchemeKind::Commitment, false)),
        _ => None,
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
        "key"
            | "k"
            | "sk"
            | "seckey"
            | "secret"
            | "secret_key"
            | "private_key"
            | "nonce"
            | "seed"
            | "wit"
            | "witness"
    )
}

fn nth_positional_arg(args: &[CallArg], idx: usize) -> Option<&CallArg> {
    args.iter().filter(|a| a.name.is_none()).nth(idx)
}

fn find_call_arg_for_param<'a>(args: &'a [CallArg], idx: usize, name: &str) -> Option<&'a CallArg> {
    args.iter()
        .find(|a| a.name.as_deref() == Some(name))
        .or_else(|| nth_positional_arg(args, idx))
}

fn arg_idx_for_expr(args: &[CallArg], target: &Expr) -> Option<usize> {
    args.iter()
        .position(|a| std::ptr::eq(&a.value.node, target))
        .or_else(|| args.iter().position(|a| &a.value.node == target))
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
        Expr::Call {
            callee,
            using,
            args,
        } => {
            collect_param_idents(&callee.node, params, out);
            for (_, u) in using {
                collect_param_idents(&u.node, params, out);
            }
            for a in args {
                collect_param_idents(&a.value.node, params, out);
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_param_idents(&x.node, params, out);
            }
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                collect_param_idents(&k.node, params, out);
                collect_param_idents(&v.node, params, out);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_param_idents(&cond.node, params, out);
            collect_param_idents(&then_expr.node, params, out);
            collect_param_idents(&else_expr.node, params, out);
        }
        _ => {}
    }
}

fn split_path_owner(path: &str) -> Option<(Option<String>, String)> {
    if path.is_empty() {
        return None;
    }
    match path.rsplit_once('.') {
        Some((owner, method)) => Some((Some(owner.to_string()), method.to_string())),
        None => Some((None, path.to_string())),
    }
}

fn lookup_scheme_info<'a>(
    schemes: &'a BTreeMap<String, SchemeInfo>,
    owner: &str,
) -> Option<&'a SchemeInfo> {
    if let Some(info) = schemes.get(owner) {
        return Some(info);
    }
    let suffix = format!(".{owner}");
    let mut matches = schemes
        .iter()
        .filter(|(qualified, _)| qualified.ends_with(&suffix));
    let (_, first) = matches.next()?;
    if matches.next().is_some() {
        return None;
    }
    Some(first)
}

fn lookup_scheme_info_scoped<'a>(
    schemes: &'a BTreeMap<String, SchemeInfo>,
    owner: &str,
    scope: &[String],
) -> Option<&'a SchemeInfo> {
    for depth in (0..=scope.len()).rev() {
        let candidate = if depth == 0 {
            owner.to_string()
        } else {
            format!("{}.{owner}", scope[..depth].join("."))
        };
        if let Some(info) = schemes.get(&candidate) {
            return Some(info);
        }
    }
    lookup_scheme_info(schemes, owner)
}

fn find_scheme_method_info<'a>(
    info: &'a SchemeInfo,
    method_name: &str,
    role: Option<&str>,
) -> Option<&'a proofoven_ir::schemes::SchemeMethodInfo> {
    info.methods
        .iter()
        .find(|m| m.name == method_name)
        .or_else(|| {
            role.and_then(|r| {
                info.methods
                    .iter()
                    .find(|m| m.role_key.as_deref() == Some(r))
            })
        })
}

fn resolve_declared_slot_arg<'a>(
    info: &SchemeInfo,
    method_name: &str,
    role: Option<&str>,
    slot_idx: Option<usize>,
    default_idx: usize,
    args: &'a [CallArg],
    arg_vals: &'a [FlowVal],
) -> Option<(&'a Expr, &'a FlowVal)> {
    let has_named = args.iter().any(|a| a.name.is_some());
    if !has_named {
        let idx = slot_idx.unwrap_or(default_idx);
        let expr = &args.get(idx)?.value.node;
        let val = arg_vals.get(idx)?;
        return Some((expr, val));
    }
    // Named arguments require an explicit declared parameter slot from `@roles`/inference.
    let target_idx = slot_idx?;
    let method_info = find_scheme_method_info(info, method_name, role)?;
    let param = method_info.params.get(target_idx)?;
    let mut matched: Option<(usize, &CallArg)> = None;
    for (i, a) in args.iter().enumerate() {
        match a.name.as_deref() {
            Some(n) if n == param.name => {
                if matched.is_some() {
                    return None;
                }
                matched = Some((i, a));
            }
            None if i == target_idx => return None,
            _ => {}
        }
    }
    let (ai, arg) = matched?;
    let val = arg_vals.get(ai)?;
    Some((&arg.value.node, val))
}

fn resolve_declared_key_arg<'a>(
    info: &SchemeInfo,
    method_name: &str,
    role: Option<&str>,
    key_idx: Option<usize>,
    default_idx: usize,
    args: &'a [CallArg],
    arg_vals: &'a [FlowVal],
) -> Option<(&'a Expr, &'a FlowVal)> {
    resolve_declared_slot_arg(info, method_name, role, key_idx, default_idx, args, arg_vals)
}

fn resolve_declared_msg_arg<'a>(
    info: &SchemeInfo,
    method_name: &str,
    role: Option<&str>,
    msg_idx: Option<usize>,
    default_idx: usize,
    args: &'a [CallArg],
    arg_vals: &'a [FlowVal],
) -> Option<(&'a Expr, &'a FlowVal)> {
    resolve_declared_slot_arg(info, method_name, role, msg_idx, default_idx, args, arg_vals)
}

fn is_scheme_hiding_path(
    path: &str,
    schemes: &BTreeMap<String, SchemeInfo>,
    scope: &[String],
) -> bool {
    let Some((Some(owner), method)) = split_path_owner(path) else {
        return false;
    };
    let Some(info) = lookup_scheme_info_scoped(schemes, &owner, scope) else {
        return false;
    };
    let role = canonical_method_role(&method);
    let prim_role = scheme_info_to_role(info);
    match (prim_role, role) {
        (PrimitiveRole::Aead | PrimitiveRole::SymEnc | PrimitiveRole::Pke, Some("encrypt")) => true,
        (PrimitiveRole::Kem, Some("encapsulate")) => true,
        (PrimitiveRole::Mac, Some("tag")) => true,
        (PrimitiveRole::Hash, Some("hash")) => true,
        (PrimitiveRole::Signature, Some("sign")) => true,
        (PrimitiveRole::Unknown, Some("commit"))
            if info.effective_kind == Some(SchemeKind::Commitment) =>
        {
            true
        }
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

fn is_known_std_curve_name(path: &str) -> bool {
    let tail = path.rsplit('.').next().unwrap_or(path);
    matches!(
        tail,
        "Ristretto255"
            | "Ed25519"
            | "Curve25519"
            | "P256"
            | "P384"
            | "P521"
            | "Secp256k1"
            | "secp256k1"
            | "BN254"
            | "BLS12_381"
    )
}

fn is_pk_crypto_namespace(name: &str) -> bool {
    let tail = name.rsplit('.').next().unwrap_or(name);
    matches!(
        tail,
        "ElGamal" | "PKE" | "RSA" | "ECIES" | "Paillier" | "KEM" | "ZKP" | "SigmaBullets"
            | "Groth16" | "Plonk"
    )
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

fn is_allowed_deriver_method(is_qualified: bool, lower_last: &str, mrole: Option<&str>) -> bool {
    if is_qualified {
        matches!(mrole, Some("tag" | "hash"))
            || matches!(
                lower_last,
                "mac" | "hmac" | "derive" | "expand" | "extract" | "eval"
            )
    } else {
        matches!(mrole, None | Some("tag" | "hash"))
    }
}

fn is_otp_pad_deriver_path(path: &str, schemes: &BTreeMap<String, SchemeInfo>) -> bool {
    let is_qualified = path.contains('.');
    let last = path.rsplit('.').next().unwrap_or(path);
    let lower_last = last.to_ascii_lowercase();
    let mrole = canonical_method_role(&lower_last);
    let schema = resolve_call_schema(path, 1, schemes);
    if matches!(
        schema.role,
        PrimitiveRole::Hash | PrimitiveRole::Kdf | PrimitiveRole::Prf | PrimitiveRole::Mac
    ) {
        return is_allowed_deriver_method(is_qualified, &lower_last, mrole);
    }
    !is_qualified
        && matches!(
            lower_last.as_str(),
            "ro" | "sha2"
                | "sha3"
                | "sha224"
                | "sha384"
                | "blake2"
                | "blake2b"
                | "blake2s"
                | "keccak"
                | "keccak256"
                | "argon2"
        )
}

fn is_unkeyed_hiding_name(tail_lc: &str) -> bool {
    (classify_stdlib_bare_fn(tail_lc) == PrimitiveRole::Hash
        && !matches!(tail_lc, "md5" | "sha1"))
        || matches!(
            tail_lc,
            "sha3"
                | "keccak"
                | "rom"
                | "ro"
                | "commit"
                | "commitment"
                | "com"
                | "prove"
                | "sim_prove"
                | "rerand"
        )
}

fn is_hiding_path_name(path: &str, schemes: &BTreeMap<String, SchemeInfo>) -> bool {
    let last = path.rsplit('.').next().unwrap_or(path);
    let lower_last = last.to_ascii_lowercase();

    // Hashing / ROM / KDF / PRF / HMAC and exact protocol operations only.
    if is_otp_pad_deriver_path(path, schemes) || is_unkeyed_hiding_name(&lower_last) {
        return true;
    }

    // Exact canonical primitive classification via `proofoven_ir::scheme_roles`.
    let schema = resolve_call_schema(path, 2, schemes);
    let mrole = canonical_method_role(&lower_last);
    match schema.role {
        PrimitiveRole::Aead | PrimitiveRole::SymEnc => {
            mrole == Some("encrypt")
                || matches!(
                    lower_last.as_str(),
                    "senc"
                        | "aead_enc"
                        | "aead_encrypt"
                        | "aes_gcm_enc"
                        | "aes_encrypt"
                        | "chacha_encrypt"
                        | "xchacha_encrypt"
                        | "sym_enc"
                )
        }
        PrimitiveRole::Pke => {
            mrole == Some("encrypt") || matches!(lower_last.as_str(), "pke_enc" | "aenc")
        }
        PrimitiveRole::Kem => mrole == Some("encapsulate") || lower_last == "kem_encaps",
        PrimitiveRole::Mac => {
            mrole == Some("tag")
                || matches!(
                    lower_last.as_str(),
                    "hmac"
                        | "hmac_sha256"
                        | "hmac_sha512"
                        | "mac"
                        | "cmac"
                        | "gmac"
                        | "kmac"
                        | "poly1305"
                )
        }
        PrimitiveRole::Signature => mrole == Some("sign") || lower_last == "ds_sign",
        PrimitiveRole::Hash | PrimitiveRole::Kdf | PrimitiveRole::Prf => {
            is_allowed_deriver_method(path.contains('.'), &lower_last, mrole)
        }
        PrimitiveRole::Otp | PrimitiveRole::Unknown => {
            // Exact bare compatibility names required by existing tests:
            // - `sign(sk, msg)` (`gw5_b4a_infoflow_tests.rs:1053`)
            // - `aead_seal(k, msg)` (`w5_infoflow_tests.rs:941`)
            matches!(lower_last.as_str(), "sign" | "aead_seal")
        }
    }
}

fn is_mul_generator_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(s) => s == "G",
        Expr::Field { field, .. } => matches!(field.as_str(), "g" | "G"),
        _ => false,
    }
}

fn is_narrowing_binop(op: BinOp) -> bool {
    matches!(
        op,
        BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::Shl
            | BinOp::Shr
            | BinOp::RotL
            | BinOp::RotR
            | BinOp::Mod
            | BinOp::Div
            | BinOp::Eq
            | BinOp::Ne
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
            | BinOp::In
            | BinOp::Iff
    )
}

fn is_full_domain_scalar_operand(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(_) | Expr::Int(_) | Expr::BigInt(_) | Expr::Bits { .. } => true,
        Expr::Unary { op, expr: inner } => match op {
            UnaryOp::Neg | UnaryOp::Inv => is_full_domain_scalar_operand(&inner.node),
            UnaryOp::Not | UnaryOp::BitNot => false,
        },
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::ClMul => {
                is_full_domain_scalar_operand(&lhs.node)
                    && is_full_domain_scalar_operand(&rhs.node)
            }
            _ => false,
        },
        _ => false,
    }
}

fn is_full_domain_scalar_exponent(expr: &Expr) -> bool {
    if is_trivial_scalar_exponent(expr) || is_zero_expr(expr) {
        return false;
    }
    match expr {
        Expr::Ident(_) => true,
        Expr::Unary { op, expr: inner } => match op {
            UnaryOp::Neg | UnaryOp::Inv => is_full_domain_scalar_exponent(&inner.node),
            UnaryOp::Not | UnaryOp::BitNot => false,
        },
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::ClMul => {
                is_full_domain_scalar_operand(&lhs.node)
                    && is_full_domain_scalar_operand(&rhs.node)
            }
            _ => false,
        },
        Expr::Field { .. } | Expr::Call { .. } => false,
        _ => false,
    }
}

fn is_full_domain_scalar_exponent_in_env(expr: &Expr, val: &FlowVal, env: &ScopeEnv) -> bool {
    if val.is_narrowed || val.is_known_zero || val.is_known_constant {
        return false;
    }
    if is_trivial_scalar_exponent(expr) || is_zero_expr(expr) {
        return false;
    }
    fn resolve_record_field<'a>(expr: &Expr, env: &'a ScopeEnv) -> Option<&'a FlowVal> {
        match expr {
            Expr::Ident(name) => env.get(name),
            Expr::Field { base, field } => match &resolve_record_field(&base.node, env)?.kind {
                FlowKind::Record(fields) => fields.get(field),
                _ => None,
            },
            _ => None,
        }
    }
    fn operand_ok(expr: &Expr, env: &ScopeEnv) -> bool {
        match expr {
            Expr::Ident(_) | Expr::Int(_) | Expr::BigInt(_) | Expr::Bits { .. } => true,
            Expr::Field { .. } => resolve_record_field(expr, env).is_some_and(|fv| {
                matches!(fv.kind, FlowKind::Scalar(..))
                    && !fv.is_narrowed
                    && !fv.is_known_zero
                    && !fv.is_known_constant
            }),
            Expr::Unary {
                op: UnaryOp::Neg | UnaryOp::Inv,
                expr: inner,
            } => operand_ok(&inner.node, env),
            Expr::Binary {
                op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::ClMul,
                lhs,
                rhs,
            } => operand_ok(&lhs.node, env) && operand_ok(&rhs.node, env),
            _ => false,
        }
    }
    if is_full_domain_scalar_exponent(expr) {
        return true;
    }
    match expr {
        Expr::Field { .. } => resolve_record_field(expr, env).is_some_and(|fv| {
            matches!(fv.kind, FlowKind::Scalar(..))
                && !fv.is_narrowed
                && !fv.is_known_zero
                && !fv.is_known_constant
        }),
        Expr::Unary {
            op: UnaryOp::Neg | UnaryOp::Inv,
            expr: inner,
        } => is_full_domain_scalar_exponent_in_env(&inner.node, val, env),
        Expr::Binary {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::ClMul,
            lhs,
            rhs,
        } => operand_ok(&lhs.node, env) && operand_ok(&rhs.node, env),
        _ => false,
    }
}

fn is_trivial_scalar_exponent(expr: &Expr) -> bool {
    match expr {
        Expr::Int(0 | 1 | -1) => true,
        Expr::BigInt(s) => matches!(s.trim(), "0" | "1" | "-1" | "+1"),
        Expr::Bits { raw, .. } => {
            let t = raw.trim().trim_start_matches("0x").trim_start_matches("0b");
            let trimmed = t.trim_start_matches(|c| c == '0' || c == '_');
            trimmed.is_empty() || trimmed == "1"
        }
        Expr::HexBytes(bs) => {
            let nonzero: Vec<u8> = bs.iter().copied().skip_while(|&b| b == 0).collect();
            nonzero.is_empty() || nonzero == [1]
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => is_trivial_scalar_exponent(&inner.node),
        _ => false,
    }
}

fn is_literal_expr(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Int(_)
            | Expr::BigInt(_)
            | Expr::Float(_)
            | Expr::Bool(_)
            | Expr::Str(_)
            | Expr::Bits { .. }
            | Expr::HexBytes(_)
    )
}

fn is_pure_deterministic_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_)
        | Expr::Ident(_) => true,
        Expr::Unary { expr: inner, .. } => is_pure_deterministic_expr(&inner.node),
        Expr::Binary { lhs, rhs, .. } => {
            is_pure_deterministic_expr(&lhs.node) && is_pure_deterministic_expr(&rhs.node)
        }
        Expr::Field { base, .. } => is_pure_deterministic_expr(&base.node),
        Expr::Index { base, index } => {
            is_pure_deterministic_expr(&base.node) && is_pure_deterministic_expr(&index.node)
        }
        Expr::Slice { base, start, end } => {
            is_pure_deterministic_expr(&base.node)
                && start
                    .as_ref()
                    .map_or(true, |s| is_pure_deterministic_expr(&s.node))
                && end
                    .as_ref()
                    .map_or(true, |e| is_pure_deterministic_expr(&e.node))
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            xs.iter().all(|x| is_pure_deterministic_expr(&x.node))
        }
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
            op: UnaryOp::Neg,
            expr: inner,
        } => is_zero_expr(&inner.node),
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Add | BinOp::Sub | BinOp::Xor => {
                (is_zero_expr(&lhs.node) && is_zero_expr(&rhs.node))
                    || (matches!(op, BinOp::Sub | BinOp::Xor)
                        && is_pure_deterministic_expr(&lhs.node)
                        && lhs.node == rhs.node)
            }
            BinOp::Mul => is_zero_expr(&lhs.node) || is_zero_expr(&rhs.node),
            _ => false,
        },
        _ => false,
    }
}

fn is_zero_expr_in_env(expr: &Expr, env: &ScopeEnv) -> bool {
    match expr {
        Expr::Ident(name) => {
            env.known_zero.contains(name)
                || env.get(name).is_some_and(|v| v.is_known_zero)
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => is_zero_expr_in_env(&inner.node, env),
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Add | BinOp::Sub | BinOp::Xor => {
                (is_zero_expr_in_env(&lhs.node, env) && is_zero_expr_in_env(&rhs.node, env))
                    || (matches!(op, BinOp::Sub | BinOp::Xor)
                        && is_pure_deterministic_expr(&lhs.node)
                        && lhs.node == rhs.node)
            }
            BinOp::Mul => is_zero_expr_in_env(&lhs.node, env) || is_zero_expr_in_env(&rhs.node, env),
            _ => false,
        },
        _ => is_zero_expr(expr),
    }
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
