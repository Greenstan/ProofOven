use proofoven_syntax::*;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

use crate::names::QualifiedName;
use crate::types::{
    AlgLatQItem, BitWordItem, CohortIr, CorruptionMode, Effect, OnHealHookIr, ProtoItem,
    ProtocolIr, TheoremItem, TypedIr, ZkTxItem,
};

/// Lower a `SourceFile` AST into a stratified, dual-BLAKE3-digested `TypedIr`.
pub fn lower_ast(ast: SourceFile) -> TypedIr {
    let blake3_digest = canonical_ast_digest(&ast.items);

    let mut stripped_items = ast.items.clone();
    let stripped_non_semantic_count = strip_top_decls(&mut stripped_items);
    let proof_pure_digest = canonical_ast_digest(&stripped_items);

    let mut ctx = LowerCtx::default();
    ctx.functionality_parties = collect_functionality_parties(&ast.items);
    ctx.visit_top_decls(&ast.items);

    let effects = if ctx.effects.is_empty() {
        vec![Effect::Pure]
    } else {
        ctx.effects.into_iter().collect()
    };

    let schemes = crate::schemes::analyze_all_schemes(&ast);

    TypedIr {
        blake3_digest,
        proof_pure_digest,
        level: ctx.level,
        bitword_items: ctx.bitword_items,
        alglatq_items: ctx.alglatq_items,
        proto_items: ctx.proto_items,
        zktx_items: ctx.zktx_items,
        theorem_items: ctx.theorem_items,
        effects,
        bigo_estimates: Vec::new(),
        stripped_non_semantic_count,
        schemes,
        ast,
    }
}

/// Serialize AST items canonically with `span` fields stripped so formatting or
/// line-number shifts from removed non-semantic nodes cannot perturb digests.
fn canonical_ast_digest(items: &[Spanned<TopDecl>]) -> String {
    let mut val = serde_json::to_value(items).unwrap_or(Value::Null);
    remove_spans(&mut val);
    let bytes = serde_json::to_vec(&val).unwrap_or_default();
    blake3::hash(&bytes).to_hex().to_string()
}

fn remove_spans(val: &mut Value) {
    match val {
        Value::Object(map) => {
            map.remove("span");
            for v in map.values_mut() {
                remove_spans(v);
            }
        }
        Value::Array(arr) => {
            for v in arr.iter_mut() {
                remove_spans(v);
            }
        }
        _ => {}
    }
}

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

fn strip_top_decls(decls: &mut Vec<Spanned<TopDecl>>) -> usize {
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
            TopDecl::Reduction { attrs, assumption, body, .. } => {
                count += strip_attrs(attrs);
                if let Some(a) = assumption {
                    count += strip_expr_nested(&mut a.node);
                }
                count += strip_stmts(body);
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
            GamePatch::OnHandler { body, .. } => count += strip_stmts(body),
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
        Expr::Slice { base, start, end } => {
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

// ---------------------------------------------------------------------------
// Lowering & Effect Inference
// ---------------------------------------------------------------------------

#[derive(Ord, PartialOrd, Eq, PartialEq)]
enum EffectKey {
    Prob,
    State,
    Oracle(String),
    Network,
    Abort,
    Trace,
    Io,
    Quantum,
}

struct LowerCtx {
    level: Level,
    module_path: Vec<String>,
    current_scheme: Option<String>,
    bitword_items: Vec<BitWordItem>,
    alglatq_items: Vec<AlgLatQItem>,
    proto_items: Vec<ProtoItem>,
    zktx_items: Vec<ZkTxItem>,
    theorem_items: Vec<TheoremItem>,
    effect_keys: BTreeSet<EffectKey>,
    effects: Vec<Effect>,
    declared_oracles: BTreeSet<String>,
    functionality_parties: BTreeMap<String, Vec<String>>,
}

impl Default for LowerCtx {
    fn default() -> Self {
        Self {
            level: Level::L1,
            module_path: Vec::new(),
            current_scheme: None,
            bitword_items: Vec::new(),
            alglatq_items: Vec::new(),
            proto_items: Vec::new(),
            zktx_items: Vec::new(),
            theorem_items: Vec::new(),
            effect_keys: BTreeSet::new(),
            effects: Vec::new(),
            declared_oracles: BTreeSet::new(),
            functionality_parties: BTreeMap::new(),
        }
    }
}

impl LowerCtx {
    fn qualified_display_name(&self, member: &str) -> String {
        QualifiedName::new(
            self.module_path.clone(),
            self.current_scheme.clone(),
            member,
        )
        .display_name()
    }
    fn add_effect(&mut self, key: EffectKey) {
        if self.effect_keys.insert(key) {
            self.effects = self
                .effect_keys
                .iter()
                .map(|k| match k {
                    EffectKey::Prob => Effect::Prob,
                    EffectKey::State => Effect::State,
                    EffectKey::Oracle(s) => Effect::Oracle(s.clone()),
                    EffectKey::Network => Effect::Network,
                    EffectKey::Abort => Effect::Abort,
                    EffectKey::Trace => Effect::Trace,
                    EffectKey::Io => Effect::Io,
                    EffectKey::Quantum => Effect::Quantum,
                })
                .collect();
        }
    }

    fn visit_top_decls(&mut self, decls: &[Spanned<TopDecl>]) {
        // First pass: collect oracle names so calls to them record Oracle(name).
        for item in decls {
            match &item.node {
                TopDecl::Oracle { name, .. } => {
                    self.declared_oracles.insert(name.clone());
                }
                TopDecl::Protocol { oracles, .. } => {
                    for (name, _) in oracles {
                        self.declared_oracles.insert(name.clone());
                    }
                }
                TopDecl::Module { body, .. } => {
                    for sub in body {
                        if let TopDecl::Oracle { name, .. } = &sub.node {
                            self.declared_oracles.insert(name.clone());
                        } else if let TopDecl::Protocol { oracles, .. } = &sub.node {
                            for (name, _) in oracles {
                                self.declared_oracles.insert(name.clone());
                            }
                        }
                    }
                }
                _ => {}
            }
        }

        for item in decls {
            self.visit_top_decl(&item.node, item.span);
        }
    }

    fn visit_top_decl(&mut self, decl: &TopDecl, span: Span) {
        match decl {
            TopDecl::Level(lvl) => {
                self.level = *lvl;
            }
            TopDecl::Module { name, body, .. } => {
                self.module_path.push(name.clone());
                self.visit_top_decls(body);
                self.module_path.pop();
            }
            TopDecl::Algebra { attrs, name, params, body, .. } => {
                let qname = self.qualified_display_name(name);
                self.alglatq_items.push(AlgLatQItem {
                    name: qname,
                    kind: "algebra".to_string(),
                    params: params.iter().map(|p| p.name.clone()).collect(),
                    device_hint: extract_device_hint(attrs),
                    span,
                });
                self.visit_top_decls(body);
            }
            TopDecl::Scheme { attrs, name, params, body, .. } => {
                let qname = self.qualified_display_name(name);
                self.alglatq_items.push(AlgLatQItem {
                    name: qname,
                    kind: "scheme".to_string(),
                    params: params.iter().map(|p| p.name.clone()).collect(),
                    device_hint: extract_device_hint(attrs),
                    span,
                });
                let prev_scheme = self.current_scheme.replace(name.clone());
                self.visit_top_decls(body);
                self.current_scheme = prev_scheme;
            }
            TopDecl::Impl { .. } => {
                // D1: `impl` blocks are ignored; do not lower their bodies into global functions or IR items.
            }
            TopDecl::SBox { attrs, name, param, ret, table, body, .. } => {
                if let Some(ty) = &param.ty {
                    self.scan_type(ty);
                }
                if let Some(ty) = ret {
                    self.scan_type(ty);
                }
                if let Some(tbl) = table {
                    for e in tbl {
                        self.scan_expr(&e.node);
                    }
                }
                self.scan_stmts(body);
                let qname = self.qualified_display_name(name);
                self.bitword_items.push(BitWordItem {
                    name: qname,
                    kind: "sbox".to_string(),
                    constant_time: crate::attrs::has_ct_attr(attrs),
                    span,
                });
            }
            TopDecl::Fn { attrs, name, params, ret, body, .. } => {
                let ct = crate::attrs::has_ct_attr(attrs);
                let bit_level = is_bit_level_fn(params, ret.as_ref());
                let device_hint = extract_device_hint(attrs);
                let qname = self.qualified_display_name(name);

                if ct || bit_level {
                    self.bitword_items.push(BitWordItem {
                        name: qname.clone(),
                        kind: "fn".to_string(),
                        constant_time: ct,
                        span,
                    });
                }
                if !bit_level || device_hint.is_some() {
                    self.alglatq_items.push(AlgLatQItem {
                        name: qname,
                        kind: "fn".to_string(),
                        params: params.iter().map(|p| p.name.clone()).collect(),
                        device_hint,
                        span,
                    });
                }
                for p in params {
                    if let Some(ty) = &p.ty {
                        self.scan_type(ty);
                    }
                    if let Some(d) = &p.default {
                        self.scan_expr(&d.node);
                    }
                }
                if let Some(r) = ret {
                    self.scan_type(r);
                }
                self.scan_stmts(body);
            }
            TopDecl::Oracle { name, params, ty, body, .. } => {
                self.add_effect(EffectKey::Oracle(name.clone()));
                for p in params {
                    if let Some(t) = &p.ty {
                        self.scan_type(t);
                    }
                }
                if let Some(t) = ty {
                    self.scan_type(t);
                }
                self.scan_stmts(body);
            }
            TopDecl::Stub { ty, constraints, body, .. } => {
                if let Some(t) = ty {
                    self.scan_type(t);
                }
                for law in &constraints.laws {
                    self.scan_expr(&law.expr.node);
                }
                self.scan_stmts(body);
            }
            TopDecl::Assumption { params, body, games, .. } => {
                for p in params {
                    if let Some(t) = &p.ty {
                        self.scan_type(t);
                    }
                    if let Some(d) = &p.default {
                        self.scan_expr(&d.node);
                    }
                }
                self.scan_stmts(body);
                self.visit_top_decls(games);
            }
            TopDecl::Reduction { params, assumption, body, .. } => {
                for p in params {
                    if let Some(t) = &p.ty {
                        self.scan_type(t);
                    }
                    if let Some(d) = &p.default {
                        self.scan_expr(&d.node);
                    }
                }
                if let Some(a) = assumption {
                    self.scan_expr(&a.node);
                }
                self.scan_stmts(body);
            }
            TopDecl::Simulator { body, .. }
            | TopDecl::Detector { body, .. }
            | TopDecl::AttackModel { body, .. }
            | TopDecl::Test { body, .. }
            | TopDecl::Property { body, .. }
            | TopDecl::Bench { body, .. }
            | TopDecl::Refine { body, .. } => {
                self.scan_stmts(body);
            }
            TopDecl::Functionality { state, body, .. } => {
                if !state.is_empty() {
                    self.add_effect(EffectKey::State);
                }
                for (_, e) in state {
                    self.scan_expr(&e.node);
                }
                self.scan_proto_stmts(body);
            }
            TopDecl::Protocol {
                name,
                parties,
                realizes,
                requires,
                assuming,
                threat,
                oracles,
                body,
                cohorts,
                ..
            } => {
                if let Some(t) = threat {
                    if is_quantum_text(t) {
                        self.add_effect(EffectKey::Quantum);
                    }
                }
                for (oname, oexpr) in oracles {
                    self.add_effect(EffectKey::Oracle(oname.clone()));
                    self.scan_expr(&oexpr.node);
                }
                for r in requires {
                    self.scan_expr(&r.node);
                }
                for a in assuming {
                    self.scan_expr(&a.node);
                }
                self.scan_proto_stmts(body);

                let inherited = if parties.is_empty() {
                    realizes
                        .as_ref()
                        .and_then(|e| realizes_head_name(&e.node))
                        .and_then(|fname| self.functionality_parties.get(&fname).cloned())
                        .unwrap_or_default()
                } else {
                    Vec::new()
                };
                let proto_item = lower_proto_item(
                    name,
                    parties,
                    &inherited,
                    realizes.as_ref().map(|e| &e.node),
                    requires,
                    assuming,
                    threat.as_deref(),
                    body,
                    cohorts,
                    span,
                );
                self.proto_items.push(proto_item);
            }
            TopDecl::ZkTx {
                name,
                public_params,
                private_params,
                state,
                requires,
                ..
            } => {
                if !state.is_empty() {
                    self.add_effect(EffectKey::State);
                }
                for (_, e) in state {
                    self.scan_expr(&e.node);
                }
                self.scan_stmts(requires);
                self.zktx_items.push(ZkTxItem {
                    name: name.clone(),
                    public_inputs: public_params.iter().map(|p| p.name.clone()).collect(),
                    private_witnesses: private_params.iter().map(|p| p.name.clone()).collect(),
                    constraint_count: count_constraints(requires),
                    span,
                });
            }
            TopDecl::Game { patches, body, .. } => {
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
            TopDecl::Scenario { attacks, steps, expects, .. } => {
                for atk in attacks {
                    self.scan_stmts(&atk.node.body);
                }
                self.scan_stmts(steps);
                for e in expects {
                    self.scan_expr(&e.node);
                }
            }
            TopDecl::Lemma { name, headers, proof, .. } => {
                self.record_theorem_or_lemma(name, headers, proof, &[], span);
            }
            TopDecl::Theorem { name, headers, proof, refine, .. } => {
                self.record_theorem_or_lemma(name, headers, proof, refine, span);
            }
            TopDecl::Stmt(s) => self.scan_stmt(s),
            TopDecl::Const { ty, value, .. } => {
                if let Some(t) = ty {
                    self.scan_type(t);
                }
                self.scan_expr(&value.node);
            }
            TopDecl::Struct { fields, .. } => {
                for (_, t) in fields {
                    self.scan_type(t);
                }
            }
            TopDecl::Enum { variants, .. } => {
                for (_, tys) in variants {
                    for t in tys {
                        self.scan_type(t);
                    }
                }
            }
            TopDecl::TypeAlias { target, .. } => {
                if let Some(t) = target {
                    self.scan_type(t);
                }
            }
            TopDecl::SchemeAlias { value, .. } => {
                self.scan_expr(&value.node);
            }
            TopDecl::Import(_) | TopDecl::SecParam { .. } | TopDecl::Sketch { .. } => {}
        }
    }

    fn record_theorem_or_lemma(
        &mut self,
        name: &str,
        headers: &TheoremHeaders,
        proof: &[Spanned<ProofItem>],
        refine: &[Spanned<Stmt>],
        span: Span,
    ) {
        if let Some(t) = &headers.threat {
            if is_quantum_text(t) {
                self.add_effect(EffectKey::Quantum);
            }
        }
        if let Some(c) = &headers.claim {
            self.scan_expr(&c.node);
        }
        if let Some(b) = &headers.bound {
            self.scan_expr(&b.node);
        }
        for r in &headers.requires {
            self.scan_expr(&r.node);
        }
        for a in &headers.assuming {
            self.scan_expr(&a.node);
        }
        self.scan_proof_items(proof);
        self.scan_stmts(refine);

        let (hop_count, admit_count) = count_hops_and_admits(proof);
        self.theorem_items.push(TheoremItem {
            name: name.to_string(),
            claim: headers.claim.as_ref().map(|e| format_expr(&e.node)),
            bound: headers.bound.as_ref().map(|e| format_expr(&e.node)),
            assuming: headers.assuming.iter().map(|e| format_expr(&e.node)).collect(),
            requires: headers.requires.iter().map(|e| format_expr(&e.node)).collect(),
            threat: headers.threat.clone(),
            hop_count,
            admit_count,
            span,
        });
    }

    fn scan_proof_items(&mut self, items: &[Spanned<ProofItem>]) {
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

    fn scan_proto_stmts(&mut self, stmts: &[Spanned<ProtoStmt>]) {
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

    fn scan_stmts(&mut self, stmts: &[Spanned<Stmt>]) {
        for s in stmts {
            self.scan_stmt(&s.node);
        }
    }

    fn scan_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Assign { pattern, ty, value } => {
                if matches!(pattern, Pattern::Index { .. } | Pattern::Field { .. }) {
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

    fn scan_type(&mut self, ty: &TypeExpr) {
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

    fn scan_expr(&mut self, expr: &Expr) {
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
            Expr::Slice { base, start, end } => {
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

/// Parse a protocol/theorem `threat` string into a structured [`CorruptionMode`].
pub fn parse_corruption_mode(threat: &str) -> CorruptionMode {
    let trimmed = threat.trim();
    let lower = trimmed.to_lowercase();

    if let Some(idx) = find_word_ci(&lower, "mobile") {
        let rest = trimmed[idx + "mobile".len()..].trim_start();
        let (threshold, threshold_const) = extract_mobile_threshold(rest);
        return CorruptionMode::Mobile {
            threshold,
            threshold_const,
        };
    }
    if find_word_ci(&lower, "covert").is_some() {
        return CorruptionMode::Covert;
    }
    if lower.contains("semi-honest")
        || lower.contains("semi_honest")
        || lower.contains("semihonest")
        || lower.contains("honest-but-curious")
    {
        return CorruptionMode::SemiHonest;
    }
    if find_word_ci(&lower, "adaptive").is_some() {
        return CorruptionMode::Adaptive;
    }
    if find_word_ci(&lower, "malicious").is_some() {
        return CorruptionMode::Malicious;
    }
    CorruptionMode::Custom(trimmed.to_string())
}

fn find_word_ci(lower: &str, word: &str) -> Option<usize> {
    let bytes = lower.as_bytes();
    let wbytes = word.as_bytes();
    if bytes.len() < wbytes.len() {
        return None;
    }
    for i in 0..=(bytes.len() - wbytes.len()) {
        if &bytes[i..i + wbytes.len()] == wbytes {
            let left_ok = i == 0 || !bytes[i - 1].is_ascii_alphanumeric();
            let right_ok =
                i + wbytes.len() == bytes.len() || !bytes[i + wbytes.len()].is_ascii_alphanumeric();
            if left_ok && right_ok {
                return Some(i);
            }
        }
    }
    None
}

fn extract_mobile_threshold(rest: &str) -> (Option<String>, Option<u64>) {
    if !rest.starts_with('(') {
        return (None, None);
    }
    // Find matching closing ')'.
    let mut depth = 0usize;
    let mut close_idx = None;
    for (i, ch) in rest.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    close_idx = Some(i);
                    break;
                }
            }
            _ => {}
        }
    }
    let inner = match close_idx {
        Some(end) => rest[1..end].trim(),
        None => rest[1..].trim(),
    };
    if inner.is_empty() {
        return (None, None);
    }

    // Split top-level comma-separated arguments.
    let mut parts = Vec::new();
    let mut start = 0usize;
    let mut pdepth = 0usize;
    for (i, ch) in inner.char_indices() {
        match ch {
            '(' | '[' | '{' => pdepth += 1,
            ')' | ']' | '}' => pdepth = pdepth.saturating_sub(1),
            ',' if pdepth == 0 => {
                parts.push(inner[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
    }
    parts.push(inner[start..].trim());

    // Look for explicit `threshold: <expr>` / `threshold = <expr>` / `t: <expr>` first.
    for part in &parts {
        let plower = part.to_lowercase();
        for prefix in ["threshold:", "threshold=", "t:", "t="] {
            if plower.starts_with(prefix) {
                let val = part[prefix.len()..].trim();
                if !val.is_empty() {
                    return (Some(val.to_string()), parse_const_u64_str(val));
                }
            }
        }
        // Also support `threshold : <expr>` with whitespace before `:` or `=`.
        if let Some(sep) = part.find([':', '=']) {
            let key = part[..sep].trim().to_lowercase();
            if key == "threshold" || key == "t" {
                let val = part[sep + 1..].trim();
                if !val.is_empty() {
                    return (Some(val.to_string()), parse_const_u64_str(val));
                }
            }
        }
    }

    // Otherwise treat first positional argument (if not a runtime class like PPT/QPT) as threshold.
    if let Some(first) = parts.first() {
        let fl = first.to_lowercase();
        if !first.is_empty() && !matches!(fl.as_str(), "ppt" | "qpt" | "unbounded") {
            return (Some((*first).to_string()), parse_const_u64_str(first));
        }
    }
    (None, None)
}

fn parse_const_u64_str(s: &str) -> Option<u64> {
    let clean: String = s.trim().chars().filter(|c| *c != '_').collect();
    if let Some(hex) = clean.strip_prefix("0x").or_else(|| clean.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).ok()
    } else if let Some(bin) = clean.strip_prefix("0b").or_else(|| clean.strip_prefix("0B")) {
        u64::from_str_radix(bin, 2).ok()
    } else if let Some(oct) = clean.strip_prefix("0o").or_else(|| clean.strip_prefix("0O")) {
        u64::from_str_radix(oct, 8).ok()
    } else {
        clean.parse::<u64>().ok()
    }
}

/// Evaluate a constant non-negative integer expression if statically known.
pub fn eval_const_u64(expr: &Expr) -> Option<u64> {
    match expr {
        Expr::Int(n) if *n >= 0 => u64::try_from(*n).ok(),
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_const_u64(&lhs.node)?;
            let r = eval_const_u64(&rhs.node)?;
            match op {
                BinOp::Add => l.checked_add(r),
                BinOp::Sub => l.checked_sub(r),
                BinOp::Mul => l.checked_mul(r),
                BinOp::Div => (r != 0).then(|| l / r),
                BinOp::Mod => (r != 0).then(|| l % r),
                BinOp::Pow => u32::try_from(r).ok().and_then(|e| l.checked_pow(e)),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Lower dedicated [`CohortDecl`] AST nodes into [`CohortIr`] entries (Spec 14 PRO-21).
pub fn lower_cohort_decls(cohorts: &[Spanned<CohortDecl>]) -> Vec<CohortIr> {
    cohorts
        .iter()
        .map(|item| {
            let CohortDecl {
                name,
                size,
                threshold,
            } = &item.node;
            let size_expr = format_expr(&size.node);
            let size_const = eval_const_u64(&size.node);
            let (threshold_expr, threshold_const) = match threshold {
                Some(t) => (Some(format_expr(&t.node)), eval_const_u64(&t.node)),
                None => (None, None),
            };
            CohortIr {
                name: name.clone(),
                size_expr,
                size_const,
                threshold_expr,
                threshold_const,
                span: item.span,
            }
        })
        .collect()
}

fn collect_functionality_parties(items: &[Spanned<TopDecl>]) -> BTreeMap<String, Vec<String>> {
    let mut out = BTreeMap::new();
    for item in items {
        match &item.node {
            TopDecl::Functionality {
                name,
                parties,
                cohorts,
                ..
            } => {
                let mut resolved = Vec::new();
                for p in parties {
                    push_unique(&mut resolved, p);
                }
                for c in lower_cohort_decls(cohorts) {
                    push_unique(&mut resolved, &c.name);
                }
                out.insert(name.clone(), resolved);
            }
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. } => {
                out.extend(collect_functionality_parties(body));
            }
            _ => {}
        }
    }
    out
}

fn realizes_head_name(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(s) => Some(s.clone()),
        Expr::Field { field, .. } => Some(field.clone()),
        Expr::Call { callee, .. } => realizes_head_name(&callee.node),
        _ => None,
    }
}

/// Lower every `TopDecl::Protocol` (including nested inside modules) into [`ProtocolIr`].
pub fn lower_protocol_irs(ast: &SourceFile) -> Vec<ProtocolIr> {
    let mut out = Vec::new();
    let functionality_parties = collect_functionality_parties(&ast.items);
    for decl in collect_all_top_decls(&ast.items) {
        if let TopDecl::Protocol {
            name,
            parties,
            realizes,
            requires,
            assuming,
            threat,
            body,
            cohorts,
            ..
        } = &decl.node
        {
            let inherited = if parties.is_empty() {
                realizes
                    .as_ref()
                    .and_then(|e| realizes_head_name(&e.node))
                    .and_then(|fname| functionality_parties.get(&fname).cloned())
                    .unwrap_or_default()
            } else {
                Vec::new()
            };
            out.push(lower_protocol_ir(
                name,
                parties,
                &inherited,
                realizes.as_ref().map(|e| &e.node),
                requires,
                assuming,
                threat.as_deref(),
                body,
                cohorts,
                decl.span,
            ));
        }
    }
    out
}

/// Collect every party identifier referenced in a protocol body along with its first-use [`Span`].
///
/// Covers `P: ...` action blocks, `P -> Q: ...` message arrows, `send ... to Q`,
/// `deliver(P, ...)`, and `on input(P, ...)` handlers.
pub fn collect_used_parties(body: &[Spanned<ProtoStmt>]) -> Vec<(String, Span)> {
    let mut out: Vec<(String, Span)> = Vec::new();
    let mut seen = BTreeSet::new();
    collect_used_parties_proto(body, &mut seen, &mut out);
    out
}

fn push_used_party(
    name: &str,
    span: Span,
    seen: &mut BTreeSet<String>,
    out: &mut Vec<(String, Span)>,
) {
    if !name.is_empty() && seen.insert(name.to_string()) {
        out.push((name.to_string(), span));
    }
}

fn collect_used_parties_proto(
    stmts: &[Spanned<ProtoStmt>],
    seen: &mut BTreeSet<String>,
    out: &mut Vec<(String, Span)>,
) {
    for item in stmts {
        match &item.node {
            ProtoStmt::State(_) => {}
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                collect_used_parties_proto(body, seen, out);
            }
            ProtoStmt::PartyBlock { party, body } => {
                push_used_party(party, item.span, seen, out);
                collect_used_parties_stmts(body, seen, out);
            }
            ProtoStmt::SendArrow { from, to, .. } => {
                push_used_party(from, item.span, seen, out);
                push_used_party(to, item.span, seen, out);
            }
            ProtoStmt::OnHandler { trigger, args, body, .. } => {
                if trigger == "input" {
                    if let Some(first) = args.first() {
                        if let Expr::Ident(p) = &first.node {
                            push_used_party(p, first.span, seen, out);
                        }
                    }
                }
                collect_used_parties_stmts(body, seen, out);
            }
            ProtoStmt::Stmt(s) => {
                collect_used_parties_single_stmt(s, item.span, seen, out);
            }
        }
    }
}

fn collect_used_parties_stmts(
    stmts: &[Spanned<Stmt>],
    seen: &mut BTreeSet<String>,
    out: &mut Vec<(String, Span)>,
) {
    for s in stmts {
        collect_used_parties_single_stmt(&s.node, s.span, seen, out);
    }
}

fn collect_used_parties_single_stmt(
    stmt: &Stmt,
    span: Span,
    seen: &mut BTreeSet<String>,
    out: &mut Vec<(String, Span)>,
) {
    match stmt {
        Stmt::Deliver { party, .. } => push_used_party(party, span, seen, out),
        Stmt::Send { to, .. } => push_used_party(to, span, seen, out),
        Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
            collect_used_parties_stmts(body, seen, out);
        }
        Stmt::If {
            then_branch,
            else_branch,
            ..
        } => {
            collect_used_parties_stmts(then_branch, seen, out);
            if let Some(eb) = else_branch {
                collect_used_parties_stmts(eb, seen, out);
            }
        }
        Stmt::Match { arms, .. } => {
            for (_, body) in arms {
                collect_used_parties_stmts(body, seen, out);
            }
        }
        _ => {}
    }
}

/// Parse a concrete `<t>-of-<n>` corruption threshold from a `threat` clause
/// (e.g. `"semi-honest (1-of-2, PPT)"` -> `Some((1, 2))`), cleanly ignoring
/// symbolic forms like `"t-of-n"`.
pub fn parse_corruption_threshold(threat: &str) -> Option<(usize, usize)> {
    let bytes = threat.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    while i < len {
        if bytes[i].is_ascii_digit()
            && (i == 0 || (!bytes[i - 1].is_ascii_alphanumeric() && bytes[i - 1] != b'_'))
        {
            let t_start = i;
            while i < len && bytes[i].is_ascii_digit() {
                i += 1;
            }
            let t_end = i;
            if i + 4 <= len && &threat[i..i + 4].to_ascii_lowercase() == "-of-" {
                let n_start = i + 4;
                let mut j = n_start;
                while j < len && bytes[j].is_ascii_digit() {
                    j += 1;
                }
                let boundary_after =
                    j == len || (!bytes[j].is_ascii_alphanumeric() && bytes[j] != b'_');
                if j > n_start && boundary_after {
                    if let (Ok(t), Ok(n)) = (
                        threat[t_start..t_end].parse::<usize>(),
                        threat[n_start..j].parse::<usize>(),
                    ) {
                        return Some((t, n));
                    }
                }
            }
        } else {
            i += 1;
        }
    }
    None
}

fn lower_protocol_ir(
    name: &str,
    declared_parties_in: &[String],
    inherited_parties_in: &[String],
    realizes: Option<&Expr>,
    requires: &[Spanned<Expr>],
    assuming: &[Spanned<Expr>],
    threat: Option<&str>,
    body: &[Spanned<ProtoStmt>],
    cohorts_in: &[Spanned<CohortDecl>],
    span: Span,
) -> ProtocolIr {
    let mut declared_parties = Vec::new();
    let mut parties = Vec::new();
    for p in declared_parties_in {
        push_unique(&mut declared_parties, p);
        push_unique(&mut parties, p);
    }
    for p in inherited_parties_in {
        push_unique(&mut parties, p);
    }
    let mut manual_rounds = 0usize;
    let mut loop_rounds = Vec::new();
    let mut has_state = false;
    let mut has_on = false;
    let mut has_loop = false;
    let mut has_send_arrow = false;
    let mut has_verify = false;
    let mut has_replay_guard = false;
    let cohorts = lower_cohort_decls(cohorts_in);
    for c in &cohorts {
        push_unique(&mut parties, &c.name);
    }
    let mut on_heal_hooks = Vec::new();

    collect_proto_info(
        body,
        &mut parties,
        &mut manual_rounds,
        &mut loop_rounds,
        &mut has_state,
        &mut has_on,
        &mut has_loop,
        &mut has_send_arrow,
        &mut has_verify,
        &mut has_replay_guard,
        &mut on_heal_hooks,
    );

    let rounds_expr = if !loop_rounds.is_empty() {
        let joined = loop_rounds.join(", ");
        if manual_rounds > 0 {
            format!("{joined} + {manual_rounds}")
        } else {
            joined
        }
    } else if manual_rounds > 0 {
        manual_rounds.to_string()
    } else if has_loop {
        "unbounded".to_string()
    } else if has_send_arrow {
        "1".to_string()
    } else {
        "0".to_string()
    };

    let stateful = has_state || has_on || !loop_rounds.is_empty() || manual_rounds > 1 || has_loop;
    let corruption_mode = threat.map(parse_corruption_mode);

    ProtocolIr {
        name: name.to_string(),
        realizes: realizes.map(format_expr),
        declared_parties,
        parties,
        rounds_expr,
        stateful,
        requires: requires.iter().map(|e| format_expr(&e.node)).collect(),
        assuming: assuming.iter().map(|e| format_expr(&e.node)).collect(),
        threat: threat.map(|s| s.to_string()),
        corruption_mode,
        cohorts,
        on_heal_hooks,
        has_verify,
        has_replay_guard,
        span,
    }
}

fn lower_proto_item(
    name: &str,
    declared_parties_in: &[String],
    inherited_parties_in: &[String],
    realizes: Option<&Expr>,
    requires: &[Spanned<Expr>],
    assuming: &[Spanned<Expr>],
    threat: Option<&str>,
    body: &[Spanned<ProtoStmt>],
    cohorts_in: &[Spanned<CohortDecl>],
    span: Span,
) -> ProtoItem {
    let p = lower_protocol_ir(
        name,
        declared_parties_in,
        inherited_parties_in,
        realizes,
        requires,
        assuming,
        threat,
        body,
        cohorts_in,
        span,
    );
    ProtoItem {
        name: p.name,
        realizes: p.realizes,
        declared_parties: p.declared_parties,
        parties: p.parties,
        rounds_expr: p.rounds_expr,
        stateful: p.stateful,
        requires: p.requires,
        assuming: p.assuming,
        threat: p.threat,
        has_verify: p.has_verify,
        has_replay_guard: p.has_replay_guard,
        span: p.span,
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_proto_info(
    stmts: &[Spanned<ProtoStmt>],
    parties: &mut Vec<String>,
    manual_rounds: &mut usize,
    loop_rounds: &mut Vec<String>,
    has_state: &mut bool,
    has_on: &mut bool,
    has_loop: &mut bool,
    has_send_arrow: &mut bool,
    has_verify: &mut bool,
    has_replay_guard: &mut bool,
    on_heal_hooks: &mut Vec<OnHealHookIr>,
) {
    for item in stmts {
        match &item.node {
            ProtoStmt::State(_) => *has_state = true,
            ProtoStmt::ManualRound { body, .. } => {
                *manual_rounds += 1;
                collect_proto_info(
                    body,
                    parties,
                    manual_rounds,
                    loop_rounds,
                    has_state,
                    has_on,
                    has_loop,
                    has_send_arrow,
                    has_verify,
                    has_replay_guard,
                    on_heal_hooks,
                );
            }
            ProtoStmt::LoopRound { range, body, .. } => {
                loop_rounds.push(format_expr(&range.node));
                collect_proto_info(
                    body,
                    parties,
                    manual_rounds,
                    loop_rounds,
                    has_state,
                    has_on,
                    has_loop,
                    has_send_arrow,
                    has_verify,
                    has_replay_guard,
                    on_heal_hooks,
                );
            }
            ProtoStmt::Phase { body, .. } => {
                collect_proto_info(
                    body,
                    parties,
                    manual_rounds,
                    loop_rounds,
                    has_state,
                    has_on,
                    has_loop,
                    has_send_arrow,
                    has_verify,
                    has_replay_guard,
                    on_heal_hooks,
                );
            }
            ProtoStmt::PartyBlock { party, body } => {
                push_unique(parties, party);
                collect_stmt_proto_info(body, parties, has_loop, has_verify, has_replay_guard);
            }
            ProtoStmt::SendArrow { from, to, .. } => {
                *has_send_arrow = true;
                push_unique(parties, from);
                push_unique(parties, to);
            }
            ProtoStmt::OnHandler { trigger, args, body, .. } => {
                *has_on = true;
                if trigger == "heal" {
                    on_heal_hooks.push(OnHealHookIr {
                        args: args.iter().map(|a| format_expr(&a.node)).collect(),
                        refreshes_state: stmts_refresh_state(body),
                        span: item.span,
                    });
                }
                if matches!(trigger.as_str(), "input" | "recv" | "corrupt" | "heal") {
                    if let Some(first) = args.first() {
                        if let Expr::Ident(p) = &first.node {
                            push_unique(parties, p);
                        }
                    }
                }
                collect_stmt_proto_info(body, parties, has_loop, has_verify, has_replay_guard);
            }
            ProtoStmt::Stmt(s) => {
                collect_single_stmt_proto_info(s, parties, has_loop, has_verify, has_replay_guard);
            }
        }
    }
}

/// Returns `true` if a sequence of statements (e.g., an `on_heal` hook body)
/// samples fresh randomness (`<-$`) or performs a non-trivial state update / resharing.
pub fn stmts_refresh_state(stmts: &[Spanned<Stmt>]) -> bool {
    stmts.iter().any(|s| stmt_refreshes_state(&s.node))
}

fn stmt_refreshes_state(stmt: &Stmt) -> bool {
    match stmt {
        Stmt::Sample { .. } => true,
        Stmt::Assign { pattern, value, .. } => {
            if expr_has_fresh_randomness_or_refresh(&value.node) {
                return true;
            }
            match pattern {
                Pattern::Wildcard => false,
                Pattern::Ident(lhs) => {
                    // Self-assignment `x = x` is a no-op; any other assignment updates state.
                    !matches!(&value.node, Expr::Ident(rhs) if rhs == lhs)
                }
                _ => true,
            }
        }
        Stmt::Expr(e) | Stmt::Output(e) | Stmt::Yield(e) => {
            expr_has_fresh_randomness_or_refresh(&e.node)
        }
        Stmt::Return(Some(e)) => expr_has_fresh_randomness_or_refresh(&e.node),
        Stmt::Send { msg, .. } | Stmt::Deliver { msg, .. } => {
            expr_has_fresh_randomness_or_refresh(&msg.node)
        }
        Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
            stmts_refresh_state(body)
        }
        Stmt::If { then_branch, else_branch, .. } => {
            stmts_refresh_state(then_branch)
                || else_branch.as_deref().is_some_and(stmts_refresh_state)
        }
        Stmt::Match { arms, .. } => arms.iter().any(|(_, b)| stmts_refresh_state(b)),
        _ => false,
    }
}

fn expr_has_fresh_randomness_or_refresh(expr: &Expr) -> bool {
    match expr {
        Expr::InlineSample(_) => true,
        Expr::Call { callee, args, .. } => {
            if let Some(name) = callee_base_name(&callee.node) {
                let low = name.to_lowercase();
                if low.contains("reshar")
                    || low.contains("refresh")
                    || low.contains("rekey")
                    || low.contains("rotate")
                    || low.contains("rerand")
                    || low.contains("renew")
                    || low.contains("update_key")
                    || low.contains("update_share")
                {
                    return true;
                }
            }
            args.iter()
                .any(|a| expr_has_fresh_randomness_or_refresh(&a.value.node))
        }
        Expr::Unary { expr, .. } => expr_has_fresh_randomness_or_refresh(&expr.node),
        Expr::Binary { lhs, rhs, .. } => {
            expr_has_fresh_randomness_or_refresh(&lhs.node)
                || expr_has_fresh_randomness_or_refresh(&rhs.node)
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            xs.iter().any(|x| expr_has_fresh_randomness_or_refresh(&x.node))
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            expr_has_fresh_randomness_or_refresh(&cond.node)
                || expr_has_fresh_randomness_or_refresh(&then_expr.node)
                || expr_has_fresh_randomness_or_refresh(&else_expr.node)
        }
        Expr::Lambda { body: LambdaBody::Expr(e), .. } => {
            expr_has_fresh_randomness_or_refresh(&e.node)
        }
        Expr::Lambda { body: LambdaBody::Block(stmts), .. } => stmts_refresh_state(stmts),
        _ => false,
    }
}

fn collect_stmt_proto_info(
    stmts: &[Spanned<Stmt>],
    parties: &mut Vec<String>,
    has_loop: &mut bool,
    has_verify: &mut bool,
    has_replay_guard: &mut bool,
) {
    for s in stmts {
        collect_single_stmt_proto_info(&s.node, parties, has_loop, has_verify, has_replay_guard);
    }
}

fn collect_single_stmt_proto_info(
    stmt: &Stmt,
    parties: &mut Vec<String>,
    has_loop: &mut bool,
    has_verify: &mut bool,
    has_replay_guard: &mut bool,
) {
    match stmt {
        Stmt::Verify { cond, abort_msg } => {
            *has_verify = true;
            if is_replay_guard_cond(&cond.node, abort_msg.as_deref()) {
                *has_replay_guard = true;
            }
        }
        Stmt::Assert { cond, msg } => {
            if is_replay_guard_cond(&cond.node, msg.as_deref()) {
                *has_replay_guard = true;
            }
        }
        Stmt::Deliver { party, .. } => push_unique(parties, party),
        Stmt::Send { to, .. } => push_unique(parties, to),
        Stmt::Expr(e) => {
            if expr_contains_verify_call(&e.node) {
                *has_verify = true;
            }
        }
        Stmt::While { body, .. } | Stmt::Loop { body } => {
            *has_loop = true;
            collect_stmt_proto_info(body, parties, has_loop, has_verify, has_replay_guard);
        }
        Stmt::For { body, .. } => {
            collect_stmt_proto_info(body, parties, has_loop, has_verify, has_replay_guard);
        }
        Stmt::If { then_branch, else_branch, .. } => {
            collect_stmt_proto_info(then_branch, parties, has_loop, has_verify, has_replay_guard);
            if let Some(eb) = else_branch {
                collect_stmt_proto_info(eb, parties, has_loop, has_verify, has_replay_guard);
            }
        }
        Stmt::Match { arms, .. } => {
            for (_, body) in arms {
                collect_stmt_proto_info(body, parties, has_loop, has_verify, has_replay_guard);
            }
        }
        _ => {}
    }
}

fn is_replay_guard_cond(cond: &Expr, _msg: Option<&str>) -> bool {
    // Structural round-freshness guard: `round == counter + 1` (or the
    // reversed `counter == round - 1`). Abort strings are diagnostics only.
    fn state_plus_one(e: &Expr) -> bool {
        match e {
            Expr::Binary { op: BinOp::Add, lhs, rhs } => {
                (matches!(lhs.node, Expr::Int(1)) && matches!(rhs.node, Expr::Ident(_)))
                    || (matches!(rhs.node, Expr::Int(1)) && matches!(lhs.node, Expr::Ident(_)))
            }
            Expr::Binary { op: BinOp::Mod, lhs, .. } => state_plus_one(&lhs.node),
            _ => false,
        }
    }
    fn round_minus_one(e: &Expr) -> bool {
        match e {
            Expr::Binary { op: BinOp::Sub, rhs, .. } if matches!(rhs.node, Expr::Int(1)) => true,
            Expr::Binary { op: BinOp::Mod, lhs, .. } => round_minus_one(&lhs.node),
            _ => false,
        }
    }
    fn matches_cond(e: &Expr) -> bool {
        match e {
            Expr::Binary { op: BinOp::And, lhs, rhs } => {
                matches_cond(&lhs.node) || matches_cond(&rhs.node)
            }
            Expr::Binary { op: BinOp::Eq, lhs, rhs } => {
                (matches!(lhs.node, Expr::Ident(_)) && state_plus_one(&rhs.node))
                    || (matches!(rhs.node, Expr::Ident(_)) && state_plus_one(&lhs.node))
                    || (matches!(lhs.node, Expr::Ident(_)) && round_minus_one(&rhs.node))
                    || (matches!(rhs.node, Expr::Ident(_)) && round_minus_one(&lhs.node))
            }
            _ => false,
        }
    }
    matches_cond(cond)
}

fn count_constraints(stmts: &[Spanned<Stmt>]) -> usize {
    let mut n = 0;
    for s in stmts {
        match &s.node {
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                n += count_constraints(body);
            }
            Stmt::If { then_branch, else_branch, .. } => {
                n += count_constraints(then_branch);
                if let Some(eb) = else_branch {
                    n += count_constraints(eb);
                }
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    n += count_constraints(body);
                }
            }
            Stmt::Print(_) | Stmt::Log(_) | Stmt::Time { .. } | Stmt::BigO { .. } | Stmt::Plot { .. } => {}
            _ => n += 1,
        }
    }
    n
}

fn count_hops_and_admits(proof: &[Spanned<ProofItem>]) -> (usize, usize) {
    let mut hops = 0usize;
    let mut admits = 0usize;
    for item in proof {
        match &item.node {
            ProofItem::Case { body, .. } => {
                let (h, a) = count_hops_and_admits(body);
                hops += h;
                admits += a;
            }
            ProofItem::HopChain { hops: chain, .. } => {
                hops += chain.len();
                for step in chain {
                    if step.strategy.kind == "admit" {
                        admits += 1;
                    }
                }
            }
            ProofItem::ByStrategy(strat) => {
                if strat.kind == "admit" {
                    admits += 1;
                }
            }
            ProofItem::Stmt(Stmt::Expr(e)) => {
                if callee_base_name_of_call(&e.node) == Some("admit") {
                    admits += 1;
                }
            }
            ProofItem::Game { .. } | ProofItem::CheckBound { .. } | ProofItem::Stmt(_) => {}
        }
    }
    (hops, admits)
}

// ---------------------------------------------------------------------------
// Shared pub(crate) AST Helpers
// ---------------------------------------------------------------------------

pub(crate) fn push_unique(vec: &mut Vec<String>, item: &str) {
    if !vec.iter().any(|x| x == item) {
        vec.push(item.to_string());
    }
}

pub(crate) fn extract_device_hint(attrs: &[Attr]) -> Option<String> {
    for attr in attrs {
        if attr.name == "device" {
            if let Some(arg) = attr.args.first() {
                let val = match &arg.value.node {
                    Expr::Ident(s) | Expr::Str(s) => s.clone(),
                    other => format_expr(other),
                };
                return Some(val);
            }
        }
    }
    None
}

pub(crate) fn is_bit_level_type(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Bits(_) | TypeExpr::Word(_) => true,
        TypeExpr::Named { path, .. } => path
            .last()
            .is_some_and(|n| matches!(n.as_str(), "Bits" | "Byte" | "Word" | "Hex" | "Bytes")),
        TypeExpr::Array { elem, .. } => is_bit_level_type(elem),
        TypeExpr::Tuple(xs) => !xs.is_empty() && xs.iter().all(is_bit_level_type),
        _ => false,
    }
}

fn is_bit_level_fn(params: &[Param], ret: Option<&TypeExpr>) -> bool {
    let any_param_bit = params.iter().any(|p| p.ty.as_ref().is_some_and(is_bit_level_type));
    let ret_bit = ret.is_some_and(is_bit_level_type);
    any_param_bit || ret_bit
}

pub(crate) fn is_io_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Field { base, .. } => {
            let root = root_ident(&base.node);
            if root == Some("io") {
                return true;
            }
            if let Expr::Field { base: inner, field } = &base.node {
                if root_ident(&inner.node) == Some("std") && field == "io" {
                    return true;
                }
            }
            false
        }
        Expr::Ident(s) => s.starts_with("io.") || s.starts_with("std.io"),
        _ => false,
    }
}

pub(crate) fn root_ident(expr: &Expr) -> Option<&str> {
    match expr {
        Expr::Ident(s) => Some(s.as_str()),
        Expr::Field { base, .. } => root_ident(&base.node),
        _ => None,
    }
}

pub(crate) fn callee_base_name(expr: &Expr) -> Option<&str> {
    match expr {
        Expr::Ident(s) => Some(s.as_str()),
        Expr::Field { field, .. } => Some(field.as_str()),
        _ => None,
    }
}

pub(crate) fn callee_base_name_of_call(expr: &Expr) -> Option<&str> {
    match expr {
        Expr::Call { callee, .. } => callee_base_name(&callee.node),
        _ => None,
    }
}

pub(crate) fn expr_contains_verify_call(expr: &Expr) -> bool {
    match expr {
        Expr::Call { callee, args, .. } => {
            if matches!(callee_base_name(&callee.node), Some("verify")) {
                return true;
            }
            expr_contains_verify_call(&callee.node)
                || args.iter().any(|a| expr_contains_verify_call(&a.value.node))
        }
        Expr::Unary { expr, .. } => expr_contains_verify_call(&expr.node),
        Expr::Binary { lhs, rhs, .. } => {
            expr_contains_verify_call(&lhs.node) || expr_contains_verify_call(&rhs.node)
        }
        _ => false,
    }
}

pub(crate) fn contains_word_ci(haystack: &str, word: &str) -> bool {
    let h = haystack.to_lowercase();
    let w = word.to_lowercase();
    let hb = h.as_bytes();
    let wb = w.as_bytes();
    if wb.is_empty() || hb.len() < wb.len() {
        return false;
    }
    for i in 0..=(hb.len() - wb.len()) {
        if &hb[i..i + wb.len()] == wb {
            let left_ok = i == 0 || !hb[i - 1].is_ascii_alphanumeric();
            let right_ok = i + wb.len() == hb.len() || !hb[i + wb.len()].is_ascii_alphanumeric();
            if left_ok && right_ok {
                return true;
            }
        }
    }
    false
}

pub(crate) fn is_quantum_text(text: &str) -> bool {
    contains_word_ci(text, "quantum")
        || contains_word_ci(text, "qpt")
        || contains_word_ci(text, "qrom")
        || contains_word_ci(text, "pq")
        || text.to_lowercase().contains("post-quantum")
}

pub(crate) fn format_expr(expr: &Expr) -> String {
    match expr {
        Expr::Int(n) => n.to_string(),
        Expr::BigInt(s) => s.clone(),
        Expr::Float(f) => f.to_string(),
        Expr::Bool(b) => b.to_string(),
        Expr::Str(s) => format!("\"{s}\""),
        Expr::Bits { raw, width } => match width {
            Some(w) => format!("{raw}:{w}"),
            None => raw.clone(),
        },
        Expr::HexBytes(bs) => proofoven_syntax::fmt::format_hex_bytes(bs),
        Expr::Ident(s) => s.clone(),
        Expr::Unary { op, expr } => match op {
            UnaryOp::Inv => format!("{}^-1", format_expr(&expr.node)),
            UnaryOp::Neg => format!("-{}", format_expr(&expr.node)),
            UnaryOp::BitNot => format!("~{}", format_expr(&expr.node)),
            UnaryOp::Not => format!("not {}", format_expr(&expr.node)),
        },
        Expr::Binary { op, lhs, rhs } => {
            let op_s = match op {
                BinOp::Pow => "^",
                BinOp::Mul => "*",
                BinOp::Div => "/",
                BinOp::Mod => "%",
                BinOp::ClMul => "clmul",
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::RotL => "<<<",
                BinOp::RotR => ">>>",
                BinOp::Shl => "<<",
                BinOp::Shr => ">>",
                BinOp::Concat => "||",
                BinOp::Inter => "inter",
                BinOp::Union => "union",
                BinOp::BitAnd => "&",
                BinOp::Xor => "xor",
                BinOp::BitOr => "|",
                BinOp::Eq => "==",
                BinOp::Ne => "!=",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                BinOp::In => "in",
                BinOp::Indist => "~=",
                BinOp::IndistComp => "~=_c",
                BinOp::IndistStat => "~=_s",
                BinOp::IndistPerf => "===",
                BinOp::IsNotion => "is",
                BinOp::And => "and",
                BinOp::Or => "or",
                BinOp::Implies => "==>",
                BinOp::Iff => "<==>",
                BinOp::Tensor => "tensor",
                BinOp::After => "after",
            };
            format!("{} {op_s} {}", format_expr(&lhs.node), format_expr(&rhs.node))
        }
        Expr::Call { callee, args, .. } => {
            let arg_s: Vec<String> = args
                .iter()
                .map(|a| match &a.name {
                    Some(n) => format!("{n} = {}", format_expr(&a.value.node)),
                    None => format_expr(&a.value.node),
                })
                .collect();
            format!("{}({})", format_expr(&callee.node), arg_s.join(", "))
        }
        Expr::Field { base, field } => format!("{}.{field}", format_expr(&base.node)),
        Expr::Index { base, index } => {
            format!("{}[{}]", format_expr(&base.node), format_expr(&index.node))
        }
        Expr::Slice { base, start, end } => {
            let s = start.as_ref().map(|e| format_expr(&e.node)).unwrap_or_default();
            let e = end.as_ref().map(|e| format_expr(&e.node)).unwrap_or_default();
            format!("{}[{s}..{e}]", format_expr(&base.node))
        }
        Expr::Range { start, end, inclusive } => {
            let sep = if *inclusive { "..=" } else { ".." };
            format!("{}{sep}{}", format_expr(&start.node), format_expr(&end.node))
        }
        Expr::Tuple(xs) => {
            let s: Vec<String> = xs.iter().map(|x| format_expr(&x.node)).collect();
            format!("({})", s.join(", "))
        }
        Expr::List(xs) => {
            let s: Vec<String> = xs.iter().map(|x| format_expr(&x.node)).collect();
            format!("[{}]", s.join(", "))
        }
        Expr::Set(xs) => {
            let s: Vec<String> = xs.iter().map(|x| format_expr(&x.node)).collect();
            format!("{{{}}}", s.join(", "))
        }
        Expr::Map(pairs) => {
            let s: Vec<String> = pairs
                .iter()
                .map(|(k, v)| format!("{}: {}", format_expr(&k.node), format_expr(&v.node)))
                .collect();
            format!("{{{}}}", s.join(", "))
        }
        Expr::ListComp { elem, var, iter, .. } => {
            format!("[{} | {} in {}]", format_expr(&elem.node), format_pattern(var), format_expr(&iter.node))
        }
        Expr::SetComp { elem, var, iter, .. } => {
            format!("{{{} | {} in {}}}", format_expr(&elem.node), format_pattern(var), format_expr(&iter.node))
        }
        Expr::Lambda { params, body } => {
            let ps: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
            let b = match body {
                LambdaBody::Expr(e) => format_expr(&e.node),
                LambdaBody::Block(_) => "{...}".to_string(),
            };
            format!("({}) => {b}", ps.join(", "))
        }
        Expr::InlineSample(e) => format!("<-$ {}", format_expr(&e.node)),
        Expr::Card(e) => format!("|{}|", format_expr(&e.node)),
        Expr::IfExpr { cond, then_expr, else_expr } => format!(
            "if {} then {} else {}",
            format_expr(&cond.node),
            format_expr(&then_expr.node),
            format_expr(&else_expr.node)
        ),
        Expr::Prob(e) => format!("Pr[{}]", format_expr(&e.node)),
        Expr::Realizes { proto, func } => {
            format!("{} realizes {}", format_expr(&proto.node), format_expr(&func.node))
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => match simulator {
            Some(sim) => format!(
                "{} indiff {} using {}",
                format_expr(&construction.node),
                format_expr(&ideal.node),
                format_expr(&sim.node)
            ),
            None => format!(
                "{} indiff {}",
                format_expr(&construction.node),
                format_expr(&ideal.node)
            ),
        },
    }
}

pub(crate) fn format_pattern(pat: &Pattern) -> String {
    match pat {
        Pattern::Ident(s) => s.clone(),
        Pattern::Wildcard => "_".to_string(),
        Pattern::Tuple(xs) => {
            let s: Vec<String> = xs.iter().map(format_pattern).collect();
            format!("({})", s.join(", "))
        }
        Pattern::Index { base, index } => format!("{base}[{}]", format_expr(&index.node)),
        Pattern::Field { base, field } => format!("{base}.{field}"),
        Pattern::Literal(e) => format_expr(&e.node),
        Pattern::Constructor { name, args } => {
            let s: Vec<String> = args.iter().map(format_pattern).collect();
            format!("{name}({})", s.join(", "))
        }
    }
}

/// Flatten all `TopDecl`s recursively inside `Module`s.
pub(crate) fn collect_all_top_decls(decls: &[Spanned<TopDecl>]) -> Vec<&Spanned<TopDecl>> {
    let mut out = Vec::new();
    for d in decls {
        out.push(d);
        match &d.node {
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. } => {
                out.extend(collect_all_top_decls(body));
            }
            TopDecl::Impl { .. } => {
                // D1: do not descend into `impl` bodies so their methods are never lowered
                // into Big-O targets or global declarations.
            }
            TopDecl::Assumption { games, .. } => {
                out.extend(collect_all_top_decls(games));
            }
            _ => {}
        }
    }
    out
}

/// Collect identifiers referenced inside an expression.
pub(crate) fn collect_expr_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(s) => {
            out.insert(s.clone());
        }
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => collect_expr_idents(&expr.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_idents(&lhs.node, out);
            collect_expr_idents(&rhs.node, out);
        }
        Expr::Call { callee, using, args } => {
            collect_expr_idents(&callee.node, out);
            for (_, e) in using {
                collect_expr_idents(&e.node, out);
            }
            for a in args {
                collect_expr_idents(&a.value.node, out);
            }
        }
        Expr::Field { base, .. } => collect_expr_idents(&base.node, out),
        Expr::Index { base, index } => {
            collect_expr_idents(&base.node, out);
            collect_expr_idents(&index.node, out);
        }
        Expr::Slice { base, start, end } => {
            collect_expr_idents(&base.node, out);
            if let Some(s) = start {
                collect_expr_idents(&s.node, out);
            }
            if let Some(e) = end {
                collect_expr_idents(&e.node, out);
            }
        }
        Expr::Range { start, end, .. } => {
            collect_expr_idents(&start.node, out);
            collect_expr_idents(&end.node, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_expr_idents(&x.node, out);
            }
        }
        Expr::Map(pairs) => {
            for (k, v) in pairs {
                collect_expr_idents(&k.node, out);
                collect_expr_idents(&v.node, out);
            }
        }
        Expr::ListComp { elem, iter, filter, .. }
        | Expr::SetComp { elem, iter, filter, .. } => {
            collect_expr_idents(&elem.node, out);
            collect_expr_idents(&iter.node, out);
            if let Some(f) = filter {
                collect_expr_idents(&f.node, out);
            }
        }
        Expr::Lambda { body: LambdaBody::Expr(e), .. } => collect_expr_idents(&e.node, out),
        Expr::Lambda { body: LambdaBody::Block(stmts), .. } => {
            collect_stmts_idents(stmts, out);
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            collect_expr_idents(&cond.node, out);
            collect_expr_idents(&then_expr.node, out);
            collect_expr_idents(&else_expr.node, out);
        }
        Expr::Realizes { proto, func } => {
            collect_expr_idents(&proto.node, out);
            collect_expr_idents(&func.node, out);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            collect_expr_idents(&construction.node, out);
            collect_expr_idents(&ideal.node, out);
            if let Some(sim) = simulator {
                collect_expr_idents(&sim.node, out);
            }
        }
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_) => {}
    }
}

pub(crate) fn collect_stmts_idents(stmts: &[Spanned<Stmt>], out: &mut BTreeSet<String>) {
    for s in stmts {
        collect_stmt_idents(&s.node, out);
    }
}

pub(crate) fn collect_stmt_idents(stmt: &Stmt, out: &mut BTreeSet<String>) {
    match stmt {
        Stmt::Assign { value, .. } => collect_expr_idents(&value.node, out),
        Stmt::Sample { dist, .. } => collect_expr_idents(&dist.node, out),
        Stmt::Recv { source, .. } => collect_expr_idents(&source.node, out),
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => collect_expr_idents(&cond.node, out),
        Stmt::Print(xs) | Stmt::Log(xs) => {
            for x in xs {
                collect_expr_idents(&x.node, out);
            }
        }
        Stmt::Leak(args) | Stmt::Plot { args } => {
            for a in args {
                collect_expr_idents(&a.value.node, out);
            }
        }
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => collect_expr_idents(&e.node, out),
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => collect_expr_idents(&msg.node, out),
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => collect_expr_idents(&e.node, out),
        Stmt::For { iter, body, .. } => {
            collect_expr_idents(&iter.node, out);
            collect_stmts_idents(body, out);
        }
        Stmt::While { cond, expected_iters, body } => {
            collect_expr_idents(&cond.node, out);
            if let Some(e) = expected_iters {
                collect_expr_idents(&e.node, out);
            }
            collect_stmts_idents(body, out);
        }
        Stmt::Loop { body } => collect_stmts_idents(body, out),
        Stmt::If { cond, then_branch, else_branch } => {
            collect_expr_idents(&cond.node, out);
            collect_stmts_idents(then_branch, out);
            if let Some(eb) = else_branch {
                collect_stmts_idents(eb, out);
            }
        }
        Stmt::Match { scrutinee, arms } => {
            collect_expr_idents(&scrutinee.node, out);
            for (_, body) in arms {
                collect_stmts_idents(body, out);
            }
        }
        Stmt::StepRound { round } => collect_expr_idents(&round.node, out),
        Stmt::Time { expr, iters, .. } => {
            collect_expr_idents(&expr.node, out);
            if let Some(i) = iters {
                collect_expr_idents(&i.node, out);
            }
        }
        Stmt::BigO { target, vary } => {
            collect_expr_idents(&target.node, out);
            for (_, e) in vary {
                collect_expr_idents(&e.node, out);
            }
        }
        Stmt::Return(None) | Stmt::Break(None) | Stmt::Abort(_) | Stmt::Continue => {}
    }
}

pub(crate) fn collect_pattern_idents(pat: &Pattern, out: &mut Vec<String>) {
    match pat {
        Pattern::Ident(s) => out.push(s.clone()),
        Pattern::Tuple(xs) | Pattern::Constructor { args: xs, .. } => {
            for x in xs {
                collect_pattern_idents(x, out);
            }
        }
        Pattern::Field { base, .. } | Pattern::Index { base, .. } => out.push(base.clone()),
        Pattern::Wildcard | Pattern::Literal(_) => {}
    }
}

