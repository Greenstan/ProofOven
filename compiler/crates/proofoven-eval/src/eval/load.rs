use super::redact::redact_report;
use super::rewrite_types::NamespaceCtx;
use super::session::EvalSession;
use super::types::ControlFlow;
use crate::namespace::{NamespaceBuilder, NamespaceKind};
use crate::value::{EvalReport, Value};
use proofoven_syntax::{Expr, SourceFile, Spanned, Stmt, TopDecl};
use std::collections::{BTreeMap, BTreeSet};

impl EvalSession {
    fn resolve_stub_ret_type<'a>(
        &'a self,
        ty: Option<&'a proofoven_syntax::TypeExpr>,
    ) -> Option<proofoven_syntax::TypeExpr> {
        use proofoven_syntax::TypeExpr;
        let t = ty?;
        let mut cur = match t {
            TypeExpr::Fn { ret, .. } => ret.as_ref(),
            other => other,
        };
        for _ in 0..16 {
            if let TypeExpr::Named { path, args } = cur {
                if args.is_empty() && path.len() == 1 {
                    if let Some(target) = self.type_aliases.get(&path[0]) {
                        cur = target;
                        continue;
                    }
                }
            }
            break;
        }
        Some(cur.clone())
    }

    pub(super) fn extract_stub_returns_byte(
        &mut self,
        ty: Option<&proofoven_syntax::TypeExpr>,
    ) -> bool {
        use proofoven_syntax::TypeExpr;
        let Some(ret) = self.resolve_stub_ret_type(ty) else {
            return false;
        };
        matches!(
            ret,
            TypeExpr::Named { path, args }
                if args.is_empty() && path.last().map(|s| s.as_str()) == Some("Byte")
        )
    }

    pub(super) fn extract_stub_output_bytes(
        &mut self,
        ty: Option<&proofoven_syntax::TypeExpr>,
    ) -> Option<usize> {
        use proofoven_syntax::TypeExpr;
        let ret = self.resolve_stub_ret_type(ty)?;
        match ret {
            TypeExpr::Named { path, args }
                if args.is_empty() && path.last().map(|s| s.as_str()) == Some("Byte") =>
            {
                Some(1)
            }
            TypeExpr::Bits(Some(expr)) => {
                if let Ok(v) = self.eval_expr_cf(&expr) {
                    if let Ok(bits) = v.as_i128() {
                        if bits > 0 {
                            let bu = usize::try_from(bits).ok()?;
                            return crate::value::Value::checked_bits_byte_len(bu).ok();
                        }
                    }
                }
                None
            }
            _ => None,
        }
    }

    pub(super) fn eval_decl_sequence_in_ctx(
        &mut self,
        items: &[Spanned<TopDecl>],
        ctx: &NamespaceCtx,
        siblings: &BTreeMap<String, String>,
        current_ns_key: Option<&str>,
        ns_builders: &mut BTreeMap<String, NamespaceBuilder>,
    ) -> Result<Value, ControlFlow> {
        let mut last = Value::Unit;
        // Phase 1: constants and security parameters (so sbox tables can read them).
        for item in items {
            if matches!(
                item.node,
                TopDecl::Const { .. } | TopDecl::SecParam { .. }
            ) {
                last = self.eval_top_decl_in_ctx(
                    &item.node,
                    ctx,
                    siblings,
                    current_ns_key,
                    ns_builders,
                )?;
            }
        }
        // Phase 2: sbox tables (DCL-12: evaluated after consts are registered).
        for item in items {
            if matches!(item.node, TopDecl::SBox { .. }) {
                last = self.eval_top_decl_in_ctx(
                    &item.node,
                    ctx,
                    siblings,
                    current_ns_key,
                    ns_builders,
                )?;
            }
        }
        // Phase 3: all remaining declarations/statements in source order.
        for item in items {
            if matches!(
                item.node,
                TopDecl::Const { .. } | TopDecl::SecParam { .. } | TopDecl::SBox { .. }
            ) {
                continue;
            }
            last = self.eval_top_decl_in_ctx(
                &item.node,
                ctx,
                siblings,
                current_ns_key,
                ns_builders,
            )?;
        }
        Ok(last)
    }

    pub fn load_file(&mut self, ast: &SourceFile) -> Result<Value, String> {
        let mut ns_builders: BTreeMap<String, NamespaceBuilder> = BTreeMap::new();
        let root_ctx = NamespaceCtx::default();
        let root_siblings: BTreeMap<String, String> = BTreeMap::new();
        // Phase 11 Step 5/6: record scheme method invertibility/redirect metadata.
        self.register_scheme_inverse_metadata(ast);
        // First pass: register declarations so mutual recursion and forward references work!
        self.register_decls_in_ctx(
            &ast.items,
            &root_ctx,
            &root_siblings,
            None,
            &mut ns_builders,
        );
        // Second pass: evaluate constants, sbox tables, then remaining declarations/statements.
        let last = self
            .eval_decl_sequence_in_ctx(
                &ast.items,
                &root_ctx,
                &root_siblings,
                None,
                &mut ns_builders,
            )
            .map_err(|cf| cf.into_error_string())?;
        // Apply global using_overrides from EvalOptions
        if !self.opts.using_overrides.is_empty() {
            let mut map = BTreeMap::new();
            for (k, target) in &self.opts.using_overrides {
                if let Some(val) = self.lookup_var(target) {
                    map.insert(k.clone(), val);
                }
            }
            if !map.is_empty() {
                self.using_stack.push(map);
            }
        }
        Ok(last)
    }

    pub(super) fn sync_namespace_builder(
        &mut self,
        ns_key: &str,
        ns_builders: &BTreeMap<String, NamespaceBuilder>,
    ) {
        if let Some(builder) = ns_builders.get(ns_key) {
            let snap = builder.snapshot();
            if builder.kind() == NamespaceKind::Module {
                self.modules.insert(ns_key.to_string(), snap.clone());
            }
            self.define_local(ns_key.to_string(), Value::Map(snap));
        }
    }

    pub fn eval_expr(&mut self, expr: &Spanned<Expr>) -> Result<Value, String> {
        self.eval_expr_cf(expr).map_err(|e| e.into_error_string())
    }

    pub fn eval_stmt(&mut self, stmt: &Spanned<Stmt>) -> Result<Value, String> {
        self.eval_stmt_cf(&stmt.node).map_err(|e| e.into_error_string())
    }

    pub fn eval_stmts(&mut self, stmts: &[Spanned<Stmt>]) -> Result<Value, String> {
        self.eval_block_cf(stmts).map_err(|e| e.into_error_string())
    }

    pub fn call_fn(&mut self, name: &str, args: Vec<Value>) -> Result<Value, String> {
        let callee = self.resolve_callable_for_host(name)?;
        self.invoke_value(&callee, args, Vec::new(), Vec::new())
    }

    /// Returns true when [`call_fn`] can resolve `name` (bare, dotted, or a unique scoped member).
    pub fn has_callable(&self, name: &str) -> bool {
        self.fns.contains_key(name) || self.resolve_callable_for_host(name).is_ok()
    }

    /// Host-API name resolution for [`call_fn`] (Wave 3 scoping).
    ///
    /// 1. A visible binding (`f`, or a stdlib name).
    /// 2. A dotted path through namespace maps (`M.f`, `Outer.Inner.get`, `S.encrypt`).
    /// 3. A bare member name that matches exactly ONE scheme/module-scoped declaration.
    ///    Ambiguous matches are an error listing every candidate, never a silent pick.
    fn resolve_callable_for_host(&self, name: &str) -> Result<Value, String> {
        if let Some(v) = self.lookup_var(name) {
            return Ok(v);
        }
        if name.contains('.') {
            let mut parts = name.split('.');
            let head = parts.next().unwrap_or_default();
            let mut cur = self
                .lookup_var(head)
                .ok_or_else(|| format!("undefined function: {name}"))?;
            for seg in parts {
                cur = match &cur {
                    Value::Map(m) => m
                        .get(seg)
                        .cloned()
                        .ok_or_else(|| format!("undefined function: {name}"))?,
                    _ => return Err(format!("undefined function: {name}")),
                };
            }
            return Ok(cur);
        }
        let mut matches: Vec<(String, Value)> = Vec::new();
        let mut seen: BTreeSet<String> = BTreeSet::new();
        if let Some(globals) = self.scopes.first() {
            for (key, val) in globals {
                if let Some(q) = proofoven_ir::names::QualifiedName::parse_internal(key) {
                    if q.member == name && !q.is_top_level() && seen.insert(key.clone()) {
                        matches.push((q.display_name(), val.clone()));
                    }
                }
            }
        }
        for key in self.fns.keys() {
            if let Some(q) = proofoven_ir::names::QualifiedName::parse_internal(key) {
                if q.member == name && !q.is_top_level() && seen.insert(key.clone()) {
                    matches.push((q.display_name(), Value::BuiltinFn(format!("fn:{key}"))));
                }
            }
        }
        match matches.len() {
            0 => Err(format!("undefined function: {name}")),
            1 => Ok(matches.pop().map(|(_, v)| v).unwrap_or(Value::Unit)),
            _ => Err(format!(
                "ambiguous function `{name}`: candidates {}; call it by qualified name",
                matches.iter().map(|(d, _)| d.as_str()).collect::<Vec<_>>().join(", ")
            )),
        }
    }

    pub fn call_protocol(
        &mut self,
        name: &str,
        proto_args: Vec<(Option<String>, Value)>,
        using_overrides: Vec<(String, Value)>,
        party_inputs: Vec<(Option<String>, Value)>,
    ) -> Result<Value, String> {
        let mut all_named = Vec::new();
        let mut pos = Vec::new();
        for (k, v) in proto_args.into_iter().chain(party_inputs.into_iter()) {
            if let Some(name) = k {
                all_named.push((name, v));
            } else {
                pos.push(v);
            }
        }
        self.exec_protocol(name, &BTreeMap::new(), pos, all_named, using_overrides)
            .map_err(|e| e.into_error_string())
    }

    pub fn to_report(&self, last_value: Value) -> EvalReport {
        let mut report = EvalReport {
            last_value,
            prints: self.prints.clone(),
            logs: self.logs.clone(),
            party_views: self.party_views.clone(),
            trace: self.trace.clone(),
            test_outcomes: self.test_outcomes.clone(),
            bench_outcomes: self.bench_outcomes.clone(),
            op_count: self.op_count,
            warnings: self.warnings.clone(),
        };
        if self.opts.redact_secrets {
            redact_report(&mut report);
        }
        report
    }
}
