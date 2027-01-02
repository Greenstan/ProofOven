use std::collections::{BTreeMap, BTreeSet};

use proofoven_syntax::*;

use crate::names::QualifiedName;
use crate::types::{AlgLatQItem, BitWordItem, Effect, ProtoItem, TheoremItem, ZkTxItem};

use super::ast_helpers::{extract_device_hint, format_expr, is_bit_level_fn, is_quantum_text};
use super::protocol::{lower_proto_item, realizes_head_name};
use super::protocol_info::{count_constraints, count_hops_and_admits};

// ---------------------------------------------------------------------------
// Lowering & Effect Inference
// ---------------------------------------------------------------------------

#[derive(Ord, PartialOrd, Eq, PartialEq)]
pub(super) enum EffectKey {
    Prob,
    State,
    Oracle(String),
    Network,
    Abort,
    Trace,
    Io,
    Quantum,
}

pub(super) struct LowerCtx {
    pub(super) level: Level,
    has_explicit_level: bool,
    module_path: Vec<String>,
    current_scheme: Option<String>,
    pub(super) bitword_items: Vec<BitWordItem>,
    pub(super) alglatq_items: Vec<AlgLatQItem>,
    pub(super) proto_items: Vec<ProtoItem>,
    pub(super) zktx_items: Vec<ZkTxItem>,
    pub(super) theorem_items: Vec<TheoremItem>,
    effect_keys: BTreeSet<EffectKey>,
    pub(super) effects: Vec<Effect>,
    pub(super) declared_oracles: BTreeSet<String>,
    pub(super) functionality_parties: BTreeMap<String, Vec<String>>,
}

impl Default for LowerCtx {
    fn default() -> Self {
        Self {
            level: Level::L1,
            has_explicit_level: false,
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
    pub(super) fn add_effect(&mut self, key: EffectKey) {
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

    pub(super) fn visit_top_decls(&mut self, decls: &[Spanned<TopDecl>]) {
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
                // Only accept top-level `level` directives and never downgrade an explicit level.
                if self.module_path.is_empty() {
                    if !self.has_explicit_level {
                        self.level = *lvl;
                        self.has_explicit_level = true;
                    } else if level_rank(*lvl) > level_rank(self.level) {
                        self.level = *lvl;
                    }
                }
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
            TopDecl::Reduction { params, assumption, body, methods, .. } => {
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
                self.visit_top_decls(methods);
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
                let qname = self.qualified_display_name(name);
                let proto_item = lower_proto_item(
                    &qname,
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
            name: self.qualified_display_name(name),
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
}

fn level_rank(lvl: Level) -> u8 {
    match lvl {
        Level::L0 => 0,
        Level::L1 => 1,
        Level::L2 => 2,
        Level::L3 => 3,
    }
}
