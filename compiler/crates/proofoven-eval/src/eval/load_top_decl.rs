use super::functor::is_functor_scheme_params_eval;
use super::rewrite_stmts::{rewrite_expr, rewrite_input_binds, rewrite_stmt, rewrite_stmts};
use super::rewrite_types::{NamespaceCtx, collect_namespace_siblings, rewrite_type_expr};
use super::session::EvalSession;
use super::types::{BenchDef, ControlFlow, ScenarioDef, TestDef};
use super::value_helpers::coerce_for_type_expr;
use crate::namespace::NamespaceBuilder;
use crate::stdlib::crypto;
use crate::value::Value;
use proofoven_syntax::{Spanned, TopDecl, TypeExpr};
use std::collections::{BTreeMap, HashSet};

impl EvalSession {
    pub(super) fn eval_top_decl_in_ctx(
        &mut self,
        decl: &TopDecl,
        ctx: &NamespaceCtx,
        siblings: &BTreeMap<String, String>,
        current_ns_key: Option<&str>,
        ns_builders: &mut BTreeMap<String, NamespaceBuilder>,
    ) -> Result<Value, ControlFlow> {
        match decl {
            TopDecl::Import(items) => {
                for item in items {
                    self.eval_import_item(item).map_err(ControlFlow::Error)?;
                }
                Ok(Value::Unit)
            }
            TopDecl::SecParam { name, default } => {
                let key = ctx.key_for(name);
                let v = if let Some(d) = default {
                    let mut rw = d.clone();
                    if !siblings.is_empty() {
                        rewrite_expr(&mut rw, siblings, &HashSet::new());
                    }
                    self.eval_expr_cf(&rw)?
                } else {
                    Value::Int(128)
                };
                self.define_local(key, v.clone());
                if let Some(ns_key) = current_ns_key {
                    if let Some(b) = ns_builders.get_mut(ns_key) {
                        b.insert_const(name, v.clone());
                    }
                    self.sync_namespace_builder(ns_key, ns_builders);
                }
                Ok(v)
            }
            TopDecl::Const { name, ty, value } => {
                let key = ctx.key_for(name);
                let mut rw_val = value.clone();
                let mut rw_ty = ty.clone();
                if !siblings.is_empty() {
                    rewrite_expr(&mut rw_val, siblings, &HashSet::new());
                    if let Some(t) = rw_ty.as_mut() {
                        rewrite_type_expr(t, siblings);
                    }
                }
                let raw = self.eval_expr_cf(&rw_val)?;
                let v =
                    coerce_for_type_expr(raw, rw_ty.as_ref(), self).map_err(ControlFlow::Error)?;
                self.const_exprs.insert(key.clone(), rw_val.clone());
                self.define_local(key, v.clone());
                if let Some(ns_key) = current_ns_key {
                    if let Some(b) = ns_builders.get_mut(ns_key) {
                        b.insert_const(name, v.clone());
                    }
                    self.sync_namespace_builder(ns_key, ns_builders);
                }
                Ok(v)
            }
            TopDecl::SchemeAlias { name, value, .. } => {
                let key = ctx.key_for(name);
                let mut rw_val = value.clone();
                if !siblings.is_empty() {
                    rewrite_expr(&mut rw_val, siblings, &HashSet::new());
                }
                let v = self.eval_expr_cf(&rw_val)?;
                self.define_local(key, v.clone());
                if let Some(ns_key) = current_ns_key {
                    if let Some(b) = ns_builders.get_mut(ns_key) {
                        b.insert_alias(name, v.clone());
                    }
                    self.sync_namespace_builder(ns_key, ns_builders);
                }
                Ok(v)
            }
            TopDecl::SBox { name, table, where_binds, .. } => {
                // DCL-12/DCL-14: evaluate S-box tables (and their `where` bindings)
                // in the second pass after consts are registered; reject
                // non-integer cells instead of silently dropping them.
                if let Some(elems) = table {
                    let key = ctx.key_for(name);
                    let empty = HashSet::new();
                    self.push_scope();
                    for (bname, bexpr) in where_binds {
                        let mut rw = bexpr.clone();
                        if !siblings.is_empty() {
                            rewrite_expr(&mut rw, siblings, &empty);
                        }
                        let bv = self.eval_expr_cf(&rw)?;
                        self.define_local(bname.clone(), bv);
                    }
                    let mut vals = Vec::with_capacity(elems.len());
                    for (idx, e) in elems.iter().enumerate() {
                        let mut rw = e.clone();
                        if !siblings.is_empty() {
                            rewrite_expr(&mut rw, siblings, &empty);
                        }
                        let v = self.eval_expr_cf(&rw)?;
                        let n = v.as_i128().map_err(|_| {
                            ControlFlow::Error(format!(
                                "sbox `{name}` table entry {idx} must be an integer, got {} ({})",
                                v.to_display_string(),
                                v.type_name()
                            ))
                        })?;
                        vals.push(n);
                    }
                    self.pop_scope();
                    if let Some(sb) = self.sboxes.get_mut(&key) {
                        sb.table = Some(vals);
                    }
                }
                Ok(Value::Unit)
            }
            TopDecl::Stub { name, ty, .. } => {
                if let Some(t) = ty {
                    let key = ctx.key_for(name);
                    let mut rw_ty = t.clone();
                    if !siblings.is_empty() {
                        rewrite_type_expr(&mut rw_ty, siblings);
                    }
                    if !self.stub_output_bytes.contains_key(&key) {
                        if let Some(out_bytes) = self.extract_stub_output_bytes(Some(&rw_ty)) {
                            self.stub_output_bytes.insert(key.clone(), out_bytes);
                        }
                    }
                    if self.extract_stub_returns_byte(Some(&rw_ty)) {
                        self.stub_returns_byte.insert(key);
                    }
                }
                Ok(Value::Unit)
            }
            TopDecl::Module {
                name, params, body, ..
            } => {
                let ns_key = ctx.key_for(name);
                let child_ctx = ctx.enter_module(name);
                let child_siblings =
                    collect_namespace_siblings(&child_ctx, params, body, siblings);
                for p in params {
                    let pkey = child_ctx.key_for(&p.name);
                    let val_opt = if let Some(d) = &p.default {
                        let mut rw_d = d.clone();
                        let mut rw_ty = p.ty.clone();
                        rewrite_expr(&mut rw_d, &child_siblings, &HashSet::new());
                        if let Some(t) = rw_ty.as_mut() {
                            rewrite_type_expr(t, &child_siblings);
                        }
                        let raw = self.eval_expr_cf(&rw_d)?;
                        Some(
                            coerce_for_type_expr(raw, rw_ty.as_ref(), self)
                                .map_err(ControlFlow::Error)?,
                        )
                    } else if p.is_secparam {
                        Some(Value::Int(128))
                    } else {
                        None
                    };
                    if let Some(v) = val_opt {
                        self.define_local(pkey, v.clone());
                        if let Some(b) = ns_builders.get_mut(&ns_key) {
                            b.insert_const(&p.name, v);
                        }
                    }
                }
                self.sync_namespace_builder(&ns_key, ns_builders);
                let last = self.eval_decl_sequence_in_ctx(
                    body,
                    &child_ctx,
                    &child_siblings,
                    Some(&ns_key),
                    ns_builders,
                )?;
                self.sync_namespace_builder(&ns_key, ns_builders);
                if let Some(parent_key) = current_ns_key {
                    let final_map = ns_builders[&ns_key].snapshot();
                    if let Some(parent_b) = ns_builders.get_mut(parent_key) {
                        parent_b.insert_nested_namespace(name, final_map);
                    }
                    self.sync_namespace_builder(parent_key, ns_builders);
                }
                Ok(last)
            }
            TopDecl::Scheme {
                name, params, body, ..
            } => {
                if is_functor_scheme_params_eval(params) {
                    return Ok(Value::Unit);
                }
                let ns_key = ctx.key_for(name);
                let child_ctx = ctx.enter_scheme(name);
                let child_siblings =
                    collect_namespace_siblings(&child_ctx, params, body, siblings);
                for p in params {
                    let pkey = child_ctx.key_for(&p.name);
                    let val_opt = if let Some(d) = &p.default {
                        let mut rw_d = d.clone();
                        let mut rw_ty = p.ty.clone();
                        rewrite_expr(&mut rw_d, &child_siblings, &HashSet::new());
                        if let Some(t) = rw_ty.as_mut() {
                            rewrite_type_expr(t, &child_siblings);
                        }
                        let raw = self.eval_expr_cf(&rw_d)?;
                        Some(
                            coerce_for_type_expr(raw, rw_ty.as_ref(), self)
                                .map_err(ControlFlow::Error)?,
                        )
                    } else if p.is_secparam {
                        Some(Value::Int(128))
                    } else {
                        None
                    };
                    if let Some(v) = val_opt {
                        self.define_local(pkey, v.clone());
                        if let Some(b) = ns_builders.get_mut(&ns_key) {
                            b.insert_const(&p.name, v);
                        }
                    }
                }
                self.sync_namespace_builder(&ns_key, ns_builders);
                let last = self.eval_decl_sequence_in_ctx(
                    body,
                    &child_ctx,
                    &child_siblings,
                    Some(&ns_key),
                    ns_builders,
                )?;
                self.sync_namespace_builder(&ns_key, ns_builders);
                if let Some(parent_key) = current_ns_key {
                    let final_map = ns_builders[&ns_key].snapshot();
                    if let Some(parent_b) = ns_builders.get_mut(parent_key) {
                        parent_b.insert_nested_namespace(name, final_map);
                    }
                    self.sync_namespace_builder(parent_key, ns_builders);
                }
                Ok(last)
            }
            TopDecl::Algebra { name, alias, .. } => {
                let key = ctx.key_for(name);
                if self.lookup_var(&key).is_none() {
                    let v = match alias {
                        Some(TypeExpr::Named { path, .. }) => {
                            let n = path.last().map(|s| s.as_str()).unwrap_or("");
                            match n {
                                "P256" => crypto::p256_namespace(),
                                "Ristretto255" => crypto::ristretto255_namespace(),
                                "BLS12_381" => crypto::bls12_381_namespace(),
                                _ => crypto::ristretto255_namespace(),
                            }
                        }
                        _ => crypto::ristretto255_namespace(),
                    };
                    self.define_local(key, v.clone());
                    if let Some(ns_key) = current_ns_key {
                        if let Some(b) = ns_builders.get_mut(ns_key) {
                            b.insert_const(name, v);
                        }
                        self.sync_namespace_builder(ns_key, ns_builders);
                    }
                }
                Ok(Value::Unit)
            }
            TopDecl::Test { name, body, .. } => {
                let mut rw_body = body.clone();
                if !siblings.is_empty() {
                    let mut shadowed = HashSet::new();
                    rewrite_stmts(&mut rw_body, siblings, &mut shadowed);
                }
                self.tests.push(TestDef {
                    name: name.clone(),
                    is_property: false,
                    trials: 1,
                    body: rw_body,
                });
                Ok(Value::Unit)
            }
            TopDecl::Property {
                name, trials, body, ..
            } => {
                let mut rw_body = body.clone();
                if !siblings.is_empty() {
                    let mut shadowed = HashSet::new();
                    rewrite_stmts(&mut rw_body, siblings, &mut shadowed);
                }
                self.tests.push(TestDef {
                    name: name.clone(),
                    is_property: true,
                    trials: *trials,
                    body: rw_body,
                });
                Ok(Value::Unit)
            }
            TopDecl::Bench { name, body, .. } => {
                let mut rw_body = body.clone();
                if !siblings.is_empty() {
                    let mut shadowed = HashSet::new();
                    rewrite_stmts(&mut rw_body, siblings, &mut shadowed);
                }
                self.benches.push(BenchDef {
                    name: name.clone().unwrap_or_else(|| "bench".to_string()),
                    body: rw_body,
                });
                Ok(Value::Unit)
            }
            TopDecl::Scenario {
                name,
                target,
                seed,
                inputs,
                parties,
                attacks,
                steps,
                expects,
                ..
            } => {
                let mut rw_target = target.clone();
                let mut rw_inputs = inputs.clone();
                let mut rw_steps = steps.clone();
                let mut rw_expects = expects.clone();
                if !siblings.is_empty() {
                    let empty = HashSet::new();
                    rewrite_expr(&mut rw_target, siblings, &empty);
                    rewrite_input_binds(&mut rw_inputs, siblings, &empty);
                    let mut shadowed = HashSet::new();
                    rewrite_stmts(&mut rw_steps, siblings, &mut shadowed);
                    for e in &mut rw_expects {
                        rewrite_expr(e, siblings, &shadowed);
                    }
                }
                self.scenarios.push(ScenarioDef {
                    name: name.clone(),
                    target: rw_target,
                    seed: *seed,
                    inputs: rw_inputs,
                    parties: parties.clone(),
                    steps: rw_steps,
                    expects: rw_expects,
                    attacks: attacks.clone(),
                });
                Ok(Value::Unit)
            }
            TopDecl::Stmt(s) => {
                if siblings.is_empty() {
                    self.eval_stmt_cf(s)
                } else {
                    let mut rw = Spanned::new(s.clone(), proofoven_syntax::Span::default());
                    let mut shadowed = HashSet::new();
                    rewrite_stmt(&mut rw, siblings, &mut shadowed);
                    self.eval_stmt_cf(&rw.node)
                }
            }
            // D1: `impl` blocks are completely ignored at runtime.
            TopDecl::Impl { .. } => Ok(Value::Unit),
            _ => Ok(Value::Unit),
        }
    }
}
