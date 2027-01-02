use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use super::legacy_attr::{
    file_allows_legacy_primitive, has_allow_legacy_attr, CLASSICAL_NAMESPACE_INFO,
    LEGACY_NAMESPACE_INFO,
};
use super::lookup::lookup_weak_or_broken_primitive;
use super::types::{LegacyPrimitiveFinding, PrimitiveInfo};

/// Scan an entire `SourceFile` AST for imports and usages of broken or legacy primitives.
pub fn scan_legacy_primitives(ast: &SourceFile) -> Vec<LegacyPrimitiveFinding> {
    let file_allowed = file_allows_legacy_primitive(&ast.source);
    let mut shadowed_schemes = BTreeSet::new();
    collect_user_scheme_names(&ast.items, &[], &mut shadowed_schemes);
    let mut import_aliases = BTreeMap::new();
    collect_legacy_import_aliases(&ast.items, &mut import_aliases);
    let mut findings = Vec::new();
    let mut ctx = ScanCtx {
        file_allowed,
        any_decl_allowed: false,
        any_decl_unallowed_for_prim: BTreeSet::new(),
        shadowed_schemes,
        scope_prefix: Vec::new(),
        import_aliases,
        local_ns_aliases: BTreeMap::new(),
        current_fn: None,
        findings: &mut findings,
    };
    ctx.scan_top_decls(&ast.items, file_allowed, None);

    if !file_allowed && ctx.any_decl_allowed {
        let allowed_prims: BTreeSet<&'static str> = ctx
            .findings
            .iter()
            .filter(|f| !f.is_import && f.allowed_by_attr)
            .map(|f| f.primitive.name)
            .collect();
        for f in ctx.findings.iter_mut() {
            if f.is_import
                && allowed_prims.contains(f.primitive.name)
                && !ctx.any_decl_unallowed_for_prim.contains(f.primitive.name)
            {
                f.allowed_by_attr = true;
            }
        }
    }

    findings
}

fn collect_user_scheme_names(
    decls: &[Spanned<TopDecl>],
    prefix: &[String],
    out: &mut BTreeSet<String>,
) {
    for item in decls {
        match &item.node {
            TopDecl::Scheme { name, body, .. } => {
                let mut child = prefix.to_vec();
                child.push(name.clone());
                out.insert(child.join("."));
                collect_user_scheme_names(body, &child, out);
            }
            TopDecl::Module { name, body, .. } | TopDecl::Algebra { name, body, .. } => {
                let mut child = prefix.to_vec();
                child.push(name.clone());
                collect_user_scheme_names(body, &child, out);
            }
            TopDecl::Impl { .. } => {}
            _ => {}
        }
    }
}

fn collect_legacy_import_aliases(
    decls: &[Spanned<TopDecl>],
    out: &mut BTreeMap<String, Vec<String>>,
) {
    for item in decls {
        match &item.node {
            TopDecl::Import(items) => {
                for imp in items {
                    if let Some(alias) = &imp.alias {
                        out.insert(alias.clone(), imp.path.clone());
                    } else if imp.group.is_empty() {
                        if let Some(last) = imp.path.last() {
                            out.entry(last.clone()).or_insert_with(|| imp.path.clone());
                        }
                    }
                }
            }
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Algebra { body, .. } => collect_legacy_import_aliases(body, out),
            TopDecl::Assumption { games, .. } => collect_legacy_import_aliases(games, out),
            _ => {}
        }
    }
}

pub(super) struct ScanCtx<'a> {
    file_allowed: bool,
    any_decl_allowed: bool,
    any_decl_unallowed_for_prim: BTreeSet<&'static str>,
    pub(super) shadowed_schemes: BTreeSet<String>,
    pub(super) scope_prefix: Vec<String>,
    import_aliases: BTreeMap<String, Vec<String>>,
    pub(super) local_ns_aliases: BTreeMap<String, Vec<String>>,
    current_fn: Option<String>,
    findings: &'a mut Vec<LegacyPrimitiveFinding>,
}

impl<'a> ScanCtx<'a> {
    pub(super) fn is_shadowed_path(&self, raw_segs: &[String], resolved: &[String]) -> bool {
        // Explicit `std.*` references (e.g. `std.legacy.MD5`, `std.classical.Caesar`,
        // or aliases resolving into `std.*`) are NEVER shadowed by user decoy schemes.
        if raw_segs.first().map(String::as_str) == Some("std")
            || resolved.first().map(String::as_str) == Some("std")
        {
            return false;
        }
        let joined = resolved.join(".");
        if self.shadowed_schemes.contains(&joined) {
            return true;
        }
        for depth in (0..=self.scope_prefix.len()).rev() {
            let cand = if depth == 0 {
                joined.clone()
            } else {
                format!("{}.{joined}", self.scope_prefix[..depth].join("."))
            };
            if self.shadowed_schemes.contains(&cand) {
                return true;
            }
        }
        false
    }

    pub(super) fn record_usage(
        &mut self,
        info: &'static PrimitiveInfo,
        span: Span,
        context: String,
        in_protocol: Option<&str>,
        is_import: bool,
        allowed: bool,
    ) {
        if !is_import && !allowed {
            self.any_decl_unallowed_for_prim.insert(info.name);
        }
        self.findings.push(LegacyPrimitiveFinding {
            primitive: info,
            span,
            context,
            in_protocol: in_protocol.map(str::to_string),
            in_function: self.current_fn.clone(),
            is_import,
            allowed_by_attr: allowed,
        });
    }

    pub(super) fn canonical_path(&self, segs: &[String]) -> Vec<String> {
        let mut out = segs.to_vec();
        if let Some(first) = out.first().cloned() {
            if let Some(mapped) = self.local_ns_aliases.get(&first) {
                let mut replaced = mapped.clone();
                replaced.extend(out.into_iter().skip(1));
                out = replaced;
            } else if let Some(mapped) = self.import_aliases.get(&first) {
                let mut replaced = mapped.clone();
                replaced.extend(out.into_iter().skip(1));
                out = replaced;
            }
        }
        out
    }

    pub(super) fn std_namespace_path(&self, segs: &[String]) -> Vec<String> {
        let resolved = self.canonical_path(segs);
        // `import std` / `import std.legacy` binds the last segment locally at runtime.
        if resolved.first().map(String::as_str) == Some("std") {
            return resolved;
        }
        resolved
    }

    fn scan_top_decls(
        &mut self,
        decls: &[Spanned<TopDecl>],
        inherited_allow: bool,
        proto_name: Option<&str>,
    ) {
        for item in decls {
            match &item.node {
                TopDecl::Import(imports) => {
                    for imp in imports {
                        self.scan_import(imp, item.span, inherited_allow, proto_name);
                    }
                }
                TopDecl::Module { attrs, name, body, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    if allow && !self.file_allowed {
                        self.any_decl_allowed = true;
                    }
                    self.scope_prefix.push(name.clone());
                    let prev_local = std::mem::take(&mut self.local_ns_aliases);
                    self.scan_top_decls(body, allow, proto_name);
                    self.local_ns_aliases = prev_local;
                    self.scope_prefix.pop();
                }
                TopDecl::Algebra { attrs, name, body, .. }
                | TopDecl::Scheme { attrs, name, body, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    if allow && !self.file_allowed {
                        self.any_decl_allowed = true;
                    }
                    self.scope_prefix.push(name.clone());
                    let prev_local = std::mem::take(&mut self.local_ns_aliases);
                    self.scan_top_decls(body, allow, proto_name);
                    self.local_ns_aliases = prev_local;
                    self.scope_prefix.pop();
                }
                TopDecl::Impl { .. } => {
                    // D1: do not treat `impl` bodies as active lowered code.
                }
                TopDecl::Protocol {
                    attrs,
                    name,
                    requires,
                    assuming,
                    oracles,
                    body,
                    ..
                } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    if allow && !self.file_allowed {
                        self.any_decl_allowed = true;
                    }
                    let ctx_lbl = format!("protocol `{name}`");
                    for r in requires {
                        self.scan_expr(&r.node, r.span, &ctx_lbl, Some(name), allow);
                    }
                    for a in assuming {
                        self.scan_expr(&a.node, a.span, &ctx_lbl, Some(name), allow);
                    }
                    for (_, o) in oracles {
                        self.scan_expr(&o.node, o.span, &ctx_lbl, Some(name), allow);
                    }
                    self.scan_proto_stmts(body, &ctx_lbl, Some(name), allow);
                }
                TopDecl::Functionality { attrs, name, state, body, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    if allow && !self.file_allowed {
                        self.any_decl_allowed = true;
                    }
                    let ctx_lbl = format!("functionality `{name}`");
                    for (_, e) in state {
                        self.scan_expr(&e.node, e.span, &ctx_lbl, proto_name, allow);
                    }
                    self.scan_proto_stmts(body, &ctx_lbl, proto_name, allow);
                }
                TopDecl::Fn { attrs, name, body, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    if allow && !self.file_allowed {
                        self.any_decl_allowed = true;
                    }
                    let ctx_lbl = format!("fn `{name}`");
                    let prev_fn = self.current_fn.replace(name.clone());
                    self.scan_stmts(body, &ctx_lbl, proto_name, allow);
                    self.current_fn = prev_fn;
                }
                TopDecl::SBox { attrs, name, table, body, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    let ctx_lbl = format!("sbox `{name}`");
                    if let Some(tbl) = table {
                        for e in tbl {
                            self.scan_expr(&e.node, e.span, &ctx_lbl, proto_name, allow);
                        }
                    }
                    self.scan_stmts(body, &ctx_lbl, proto_name, allow);
                }
                TopDecl::Game { attrs, name, patches, body, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    let ctx_lbl = format!("game `{name}`");
                    for p in patches {
                        match &p.node {
                            GamePatch::Replace { target, replacement } => {
                                self.scan_expr(&target.node, target.span, &ctx_lbl, proto_name, allow);
                                self.scan_expr(&replacement.node, replacement.span, &ctx_lbl, proto_name, allow);
                            }
                            GamePatch::OnHandler { guard, body, .. } => {
                                if let Some(g) = guard {
                                    self.scan_expr(&g.node, g.span, &ctx_lbl, proto_name, allow);
                                }
                                self.scan_stmts(body, &ctx_lbl, proto_name, allow);
                            }
                            GamePatch::Stmt(s) => self.scan_stmt(s, p.span, &ctx_lbl, proto_name, allow),
                        }
                    }
                    self.scan_stmts(body, &ctx_lbl, proto_name, allow);
                }
                TopDecl::Stub { attrs, name, constraints, body, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    if allow && !self.file_allowed {
                        self.any_decl_allowed = true;
                    }
                    let ctx_lbl = format!("declaration `{name}`");
                    for law in &constraints.laws {
                        self.scan_expr(&law.expr.node, law.expr.span, &ctx_lbl, proto_name, allow);
                    }
                    self.scan_stmts(body, &ctx_lbl, proto_name, allow);
                }
                TopDecl::Assumption { attrs, name, body, games, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    if allow && !self.file_allowed {
                        self.any_decl_allowed = true;
                    }
                    let ctx_lbl = format!("assumption `{name}`");
                    self.scan_stmts(body, &ctx_lbl, proto_name, allow);
                    self.scan_top_decls(games, allow, proto_name);
                }
                TopDecl::Reduction { attrs, name, assumption, body, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    if allow && !self.file_allowed {
                        self.any_decl_allowed = true;
                    }
                    let ctx_lbl = format!("reduction `{name}`");
                    if let Some(a) = assumption {
                        self.scan_expr(&a.node, a.span, &ctx_lbl, proto_name, allow);
                    }
                    self.scan_stmts(body, &ctx_lbl, proto_name, allow);
                }
                TopDecl::Simulator { attrs, name, body, .. }
                | TopDecl::Oracle { attrs, name, body, .. }
                | TopDecl::Test { attrs, name, body, .. }
                | TopDecl::Property { attrs, name, body, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    if allow && !self.file_allowed {
                        self.any_decl_allowed = true;
                    }
                    let ctx_lbl = format!("declaration `{name}`");
                    self.scan_stmts(body, &ctx_lbl, proto_name, allow);
                }
                TopDecl::Bench { attrs, name, body } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    let ctx_lbl = format!("bench `{}`", name.as_deref().unwrap_or("anonymous"));
                    self.scan_stmts(body, &ctx_lbl, proto_name, allow);
                }
                TopDecl::Scenario { attrs, name, attacks, steps, expects, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    let ctx_lbl = format!("scenario `{name}`");
                    for atk in attacks {
                        self.scan_stmts(&atk.node.body, &ctx_lbl, proto_name, allow);
                    }
                    self.scan_stmts(steps, &ctx_lbl, proto_name, allow);
                    for e in expects {
                        self.scan_expr(&e.node, e.span, &ctx_lbl, proto_name, allow);
                    }
                }
                TopDecl::ZkTx { attrs, name, requires, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    let ctx_lbl = format!("zk_tx `{name}`");
                    self.scan_stmts(requires, &ctx_lbl, proto_name, allow);
                }
                TopDecl::Theorem { attrs, name, headers, proof, refine, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    let ctx_lbl = format!("theorem `{name}`");
                    self.scan_headers(headers, &ctx_lbl, proto_name, allow);
                    self.scan_proof(proof, &ctx_lbl, proto_name, allow);
                    self.scan_stmts(refine, &ctx_lbl, proto_name, allow);
                }
                TopDecl::Lemma { attrs, name, headers, proof, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    let ctx_lbl = format!("lemma `{name}`");
                    self.scan_headers(headers, &ctx_lbl, proto_name, allow);
                    self.scan_proof(proof, &ctx_lbl, proto_name, allow);
                }
                TopDecl::Const { name, value, .. } | TopDecl::SchemeAlias { name, value, .. } => {
                    let ctx_lbl = format!("const `{name}`");
                    self.scan_expr(&value.node, value.span, &ctx_lbl, proto_name, inherited_allow);
                }
                TopDecl::Stmt(s) => {
                    self.scan_stmt(s, item.span, "top-level script", proto_name, inherited_allow);
                }
                TopDecl::Detector { .. }
                | TopDecl::AttackModel { .. }
                | TopDecl::Level(_)
                | TopDecl::SecParam { .. }
                | TopDecl::TypeAlias { .. }
                | TopDecl::Struct { .. }
                | TopDecl::Enum { .. }
                | TopDecl::Sketch { .. }
                | TopDecl::Refine { .. } => {}
            }
        }
    }

    fn scan_import(
        &mut self,
        imp: &ImportItem,
        span: Span,
        allowed: bool,
        proto_name: Option<&str>,
    ) {
        let joined = imp.path.join(".");
        let is_classical = imp.path.len() >= 2 && imp.path[0] == "std" && imp.path[1] == "classical";
        let is_legacy = imp.path.len() >= 2 && imp.path[0] == "std" && imp.path[1] == "legacy";

        if !imp.group.is_empty() {
            let mut matched_any = false;
            for sym in &imp.group {
                if let Some(info) = lookup_weak_or_broken_primitive(sym) {
                    matched_any = true;
                    self.record_usage(
                        info,
                        span,
                        format!("import `{joined}.{sym}`"),
                        proto_name,
                        true,
                        allowed,
                    );
                }
            }
            if !matched_any && (is_classical || is_legacy) {
                let info = if is_classical {
                    &CLASSICAL_NAMESPACE_INFO
                } else {
                    &LEGACY_NAMESPACE_INFO
                };
                self.record_usage(info, span, format!("import `{joined}.{{...}}`"), proto_name, true, allowed);
            }
            return;
        }

        if let Some(last) = imp.path.last() {
            if let Some(info) = lookup_weak_or_broken_primitive(last) {
                self.record_usage(info, span, format!("import `{joined}`"), proto_name, true, allowed);
                return;
            }
        }

        if is_classical {
            self.record_usage(
                &CLASSICAL_NAMESPACE_INFO,
                span,
                format!("import `{joined}`"),
                proto_name,
                true,
                allowed,
            );
        } else if is_legacy {
            self.record_usage(
                &LEGACY_NAMESPACE_INFO,
                span,
                format!("import `{joined}`"),
                proto_name,
                true,
                allowed,
            );
        }
    }
}
