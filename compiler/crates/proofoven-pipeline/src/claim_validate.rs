//! Strict security-notion resolution and AST call-graph scope indexing.

use crate::claim_types::{
    collect_games_in_ast, collect_notion_claims_in_ast, collect_scheme_names_in_ast,
    suggest_close_names,
};
use crate::legacy_flow::{
    collect_expr_idents_bake, collect_proto_stmts_bake, collect_stmt_idents_bake,
};
use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict, TypedIr};
use proofoven_prover::{lookup_std_notion, STD_NOTIONS_V1};
use proofoven_syntax::{GamePatch, ProofItem, SourceFile, Spanned, TopDecl};
use std::collections::{BTreeMap, BTreeSet};

/// Strictly resolve every `claim: S is N` notion and scheme name against
/// `std.notions` / declared games and declared schemes.
pub fn validate_claim_notion_resolution(ast: &SourceFile, ir: &TypedIr) -> Vec<DiagnosticEnvelope> {
    let mut locs = Vec::new();
    collect_notion_claims_in_ast(&ast.items, &mut locs);
    if locs.is_empty() {
        return Vec::new();
    }
    let mut declared_games = BTreeSet::new();
    collect_games_in_ast(&ast.items, &mut declared_games);
    let mut scheme_names = BTreeSet::new();
    for s in &ir.schemes {
        scheme_names.insert(s.name.clone());
        scheme_names.insert(s.qualified_name.clone());
    }
    collect_scheme_names_in_ast(&ast.items, &mut scheme_names);

    let mut notion_candidates: Vec<String> =
        STD_NOTIONS_V1.iter().map(|n| n.name.to_string()).collect();
    notion_candidates.extend(declared_games.iter().cloned());
    let registered_list = STD_NOTIONS_V1
        .iter()
        .map(|n| n.name)
        .collect::<Vec<_>>()
        .join(", ");

    let mut diags = Vec::new();
    for loc in &locs {
        let scheme_ok = if loc.scheme_name.contains('.') {
            scheme_names.contains(&loc.scheme_name)
        } else {
            let local_qual = loc
                .module_path
                .as_ref()
                .map(|m| format!("{m}.{}", loc.scheme_name));
            let scheme_leaf = loc.scheme_name.rsplit('.').next().unwrap_or(&loc.scheme_name);
            local_qual
                .as_deref()
                .is_some_and(|q| scheme_names.contains(q))
                || scheme_names.contains(&loc.scheme_name)
                || scheme_names
                    .iter()
                    .any(|n| n == scheme_leaf || n.rsplit('.').next() == Some(scheme_leaf))
        };
        if !scheme_ok {
            diags.push(
                DiagnosticEnvelope::error(
                    "E_PROVER_UNBOUND_GAME",
                    OvenVerdict::Underbaked,
                    loc.scheme_span,
                    format!(
                        "claim scheme '{}' in '{}' (`{} is {}`) does not resolve to any declared `scheme` in scope",
                        loc.scheme_name, loc.qualified_theorem_name, loc.scheme_name, loc.notion_raw
                    ),
                )
                .with_cause(BurnCause::CapabilityGap)
                .with_repair(format!(
                    "Declare `scheme {} is <Kind>:` in scope before stating `claim: {} is {}`.",
                    loc.scheme_name, loc.scheme_name, loc.notion_raw
                )),
            );
        }

        let raw = loc.notion_raw.trim();
        let stripped = raw.strip_prefix("std.notions.").unwrap_or(raw);
        let is_std = lookup_std_notion(raw).is_some();
        let is_declared_game = declared_games.iter().any(|g| {
            g == raw
                || g.eq_ignore_ascii_case(raw)
                || g == stripped
                || g.eq_ignore_ascii_case(stripped)
        });
        if !is_std && !is_declared_game {
            let suggestions = suggest_close_names(stripped, &notion_candidates);
            let mut msg = format!(
                "unknown security notion '{}' in claim `{} is {}` (not registered in std.notions and not a declared `game` notion in scope)",
                raw, loc.scheme_name, raw
            );
            if suggestions.is_empty() {
                msg.push_str(&format!("; registered std.notions are: {registered_list}"));
            } else {
                msg.push_str(&format!(
                    "; did you mean {}?",
                    suggestions
                        .iter()
                        .map(|s| format!("`{s}`"))
                        .collect::<Vec<_>>()
                        .join(" or ")
                ));
            }
            let mut diag = DiagnosticEnvelope::error(
                "E_PROVER_UNKNOWN_NOTION",
                OvenVerdict::Underbaked,
                loc.notion_span,
                msg,
            )
            .with_cause(BurnCause::CapabilityGap)
            .with_repair(format!(
                "Use a registered std.notions notion (e.g. IND_CPA, IND_CCA2, EUF_CMA, PRP, SPRP) or declare `game {raw}:` in scope."
            ));
            if let Some(first) = suggestions.first() {
                diag = diag.with_repair(format!("Did you mean `{first}`?"));
            }
            diags.push(diag);
        }
    }
    diags
}

pub(crate) fn collect_proof_item_games_and_refs(
    items: &[Spanned<ProofItem>],
    game_refs: &mut BTreeMap<String, BTreeSet<String>>,
    hop_targets: &mut BTreeSet<String>,
) {
    for item in items {
        match &item.node {
            ProofItem::Game {
                name,
                base,
                patches,
                body,
            } => {
                let entry = game_refs.entry(name.clone()).or_default();
                if let Some(b) = base {
                    collect_expr_idents_bake(&b.node, entry);
                }
                for p in patches {
                    match &p.node {
                        GamePatch::Replace {
                            target,
                            replacement,
                        } => {
                            collect_expr_idents_bake(&target.node, entry);
                            collect_expr_idents_bake(&replacement.node, entry);
                        }
                        GamePatch::OnHandler {
                            args, guard, body, ..
                        } => {
                            for a in args {
                                collect_expr_idents_bake(&a.node, entry);
                            }
                            if let Some(g) = guard {
                                collect_expr_idents_bake(&g.node, entry);
                            }
                            for s in body {
                                collect_stmt_idents_bake(&s.node, entry);
                            }
                        }
                        GamePatch::Stmt(s) => collect_stmt_idents_bake(s, entry),
                    }
                }
                for s in body {
                    collect_stmt_idents_bake(&s.node, entry);
                }
                hop_targets.insert(name.clone());
            }
            ProofItem::HopChain { start, hops } => {
                collect_expr_idents_bake(&start.node, hop_targets);
                for h in hops {
                    collect_expr_idents_bake(&h.target.node, hop_targets);
                }
            }
            ProofItem::Case { body, .. } => {
                collect_proof_item_games_and_refs(body, game_refs, hop_targets);
            }
            _ => {}
        }
    }
}

pub(crate) struct TheoremScopeEntry {
    pub(crate) name: String,
    pub(crate) qualified_name: String,
    pub(crate) module_path: Option<String>,
    pub(crate) claim_games: BTreeSet<String>,
}

pub(crate) struct AstScopeIndex {
    pub(crate) fn_refs: BTreeMap<String, BTreeSet<String>>,
    pub(crate) game_refs: BTreeMap<String, BTreeSet<String>>,
    pub(crate) scheme_refs: BTreeMap<String, BTreeSet<String>>,
    pub(crate) scheme_qualified_by_leaf: BTreeMap<String, Vec<String>>,
    pub(crate) theorem_modules: BTreeMap<String, String>,
    pub(crate) theorem_entries: Vec<TheoremScopeEntry>,
    pub(crate) proto_refs: BTreeMap<String, BTreeSet<String>>,
    pub(crate) zktx_refs: BTreeMap<String, BTreeSet<String>>,
    pub(crate) theorem_claim_games: BTreeMap<String, BTreeSet<String>>,
}

impl AstScopeIndex {
    pub(crate) fn build(items: &[Spanned<TopDecl>]) -> Self {
        let mut idx = Self {
            fn_refs: BTreeMap::new(),
            game_refs: BTreeMap::new(),
            scheme_refs: BTreeMap::new(),
            scheme_qualified_by_leaf: BTreeMap::new(),
            theorem_modules: BTreeMap::new(),
            theorem_entries: Vec::new(),
            proto_refs: BTreeMap::new(),
            zktx_refs: BTreeMap::new(),
            theorem_claim_games: BTreeMap::new(),
        };
        let mut module_stack = Vec::new();
        idx.visit(items, &mut module_stack);
        idx
    }

    fn visit(&mut self, items: &[Spanned<TopDecl>], module_stack: &mut Vec<String>) {
        for item in items {
            match &item.node {
                TopDecl::Module { name, body, .. } => {
                    module_stack.push(name.clone());
                    self.visit(body, module_stack);
                    module_stack.pop();
                }
                TopDecl::Algebra { body, .. } | TopDecl::Impl { body, .. } => {
                    self.visit(body, module_stack);
                }
                TopDecl::Scheme { name, body, .. } => {
                    let mut refs = BTreeSet::new();
                    collect_body_declared_fns_and_refs(body, &mut refs);
                    let qualified = if module_stack.is_empty() {
                        name.clone()
                    } else {
                        format!("{}.{name}", module_stack.join("."))
                    };
                    self.scheme_refs
                        .entry(qualified.clone())
                        .or_default()
                        .extend(refs.clone());
                    let qual_list = self
                        .scheme_qualified_by_leaf
                        .entry(name.clone())
                        .or_default();
                    if !qual_list.contains(&qualified) {
                        qual_list.push(qualified.clone());
                    }
                    if qualified == *name {
                        // Top-level (unqualified) scheme already stored under `name`.
                    } else if qual_list.len() == 1 {
                        self.scheme_refs
                            .entry(name.clone())
                            .or_default()
                            .extend(refs);
                    } else {
                        self.scheme_refs.remove(name);
                    }
                    self.visit(body, module_stack);
                }
                TopDecl::Assumption { games, .. } => self.visit(games, module_stack),
                TopDecl::Fn { name, body, .. } => {
                    let entry = self.fn_refs.entry(name.clone()).or_default();
                    for s in body {
                        collect_stmt_idents_bake(&s.node, entry);
                    }
                }
                TopDecl::Game {
                    name,
                    base,
                    patches,
                    body,
                    ..
                } => {
                    let entry = self.game_refs.entry(name.clone()).or_default();
                    if let Some(b) = base {
                        collect_expr_idents_bake(&b.node, entry);
                    }
                    for p in patches {
                        match &p.node {
                            GamePatch::Replace {
                                target,
                                replacement,
                            } => {
                                collect_expr_idents_bake(&target.node, entry);
                                collect_expr_idents_bake(&replacement.node, entry);
                            }
                            GamePatch::OnHandler {
                                args, guard, body, ..
                            } => {
                                for a in args {
                                    collect_expr_idents_bake(&a.node, entry);
                                }
                                if let Some(g) = guard {
                                    collect_expr_idents_bake(&g.node, entry);
                                }
                                for s in body {
                                    collect_stmt_idents_bake(&s.node, entry);
                                }
                            }
                            GamePatch::Stmt(s) => collect_stmt_idents_bake(s, entry),
                        }
                    }
                    for s in body {
                        collect_stmt_idents_bake(&s.node, entry);
                    }
                }
                TopDecl::Protocol { name, body, .. } => {
                    let mut stmts = Vec::new();
                    collect_proto_stmts_bake(body, &mut stmts);
                    let entry = self.proto_refs.entry(name.clone()).or_default();
                    for s in stmts {
                        collect_stmt_idents_bake(s, entry);
                    }
                }
                TopDecl::ZkTx { name, requires, .. } => {
                    let entry = self.zktx_refs.entry(name.clone()).or_default();
                    for s in requires {
                        collect_stmt_idents_bake(&s.node, entry);
                    }
                }
                TopDecl::Theorem {
                    name,
                    headers,
                    proof,
                    ..
                }
                | TopDecl::Lemma {
                    name,
                    headers,
                    proof,
                    ..
                } => {
                    let module_path = (!module_stack.is_empty()).then(|| module_stack.join("."));
                    let qualified_name = match module_path {
                        Some(ref m) => format!("{m}.{name}"),
                        None => name.clone(),
                    };
                    if let Some(ref m) = module_path {
                        self.theorem_modules
                            .insert(qualified_name.clone(), m.clone());
                    }
                    let mut endpoints = BTreeSet::new();
                    if let Some(claim) = &headers.claim {
                        collect_expr_idents_bake(&claim.node, &mut endpoints);
                    }
                    let mut local_games = BTreeMap::new();
                    collect_proof_item_games_and_refs(proof, &mut local_games, &mut endpoints);
                    for (gname, grefs) in local_games {
                        self.game_refs.entry(gname).or_default().extend(grefs);
                    }
                    self.theorem_claim_games
                        .entry(qualified_name.clone())
                        .or_default()
                        .extend(endpoints.clone());
                    self.theorem_entries.push(TheoremScopeEntry {
                        name: name.clone(),
                        qualified_name,
                        module_path,
                        claim_games: endpoints,
                    });
                }
                _ => {}
            }
        }
    }

    pub(crate) fn transitive_closure(&self, seeds: &BTreeSet<String>) -> BTreeSet<String> {
        let mut visited = seeds.clone();
        let mut frontier: Vec<String> = seeds.iter().cloned().collect();
        while let Some(cur) = frontier.pop() {
            if let Some(nexts) = self.fn_refs.get(&cur) {
                for n in nexts {
                    if visited.insert(n.clone()) {
                        frontier.push(n.clone());
                    }
                }
            }
            if let Some(nexts) = self.game_refs.get(&cur) {
                for n in nexts {
                    if visited.insert(n.clone()) {
                        frontier.push(n.clone());
                    }
                }
            }
        }
        visited
    }
}

fn collect_body_declared_fns_and_refs(body: &[Spanned<TopDecl>], out: &mut BTreeSet<String>) {
    for item in body {
        match &item.node {
            TopDecl::Fn { name, body, .. } => {
                out.insert(name.clone());
                for s in body {
                    collect_stmt_idents_bake(&s.node, out);
                }
            }
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => collect_body_declared_fns_and_refs(body, out),
            _ => {}
        }
    }
}
