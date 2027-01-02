use super::functionality_helpers::{make_functionality_value, rewrite_func_proto_stmts};
use super::functor::is_functor_scheme_params_eval;
use super::rewrite_stmts::{rewrite_expr, rewrite_proto_stmts, rewrite_stmts};
use super::rewrite_types::{NamespaceCtx, collect_namespace_siblings, format_type_expr, rewrite_param, rewrite_params, rewrite_type_expr};
use super::session::EvalSession;
use super::types::{FnDef, FunctionalityDef, ProtocolDef, SBoxDef, ZkTxDef};
use super::value_helpers::make_enum_variant;
use crate::namespace::NamespaceBuilder;
use crate::value::Value;
use proofoven_syntax::{Expr, ProtoStmt, Spanned, TopDecl};
use std::collections::{BTreeMap, HashSet};

impl EvalSession {
    pub(super) fn register_decls_in_ctx(
        &mut self,
        items: &[Spanned<TopDecl>],
        ctx: &NamespaceCtx,
        siblings: &BTreeMap<String, String>,
        current_ns_key: Option<&str>,
        ns_builders: &mut BTreeMap<String, NamespaceBuilder>,
    ) {
        for item in items {
            match &item.node {
                TopDecl::Fn {
                    attrs,
                    name,
                    params,
                    ret,
                    body,
                    ..
                } => {
                    let key = ctx.key_for(name);
                    let mut rw_params = params.clone();
                    let mut rw_ret = ret.clone();
                    let mut rw_body = body.clone();
                    if !siblings.is_empty() {
                        let mut shadowed = HashSet::new();
                        rewrite_params(&mut rw_params, siblings, &mut shadowed);
                        if let Some(r) = rw_ret.as_mut() {
                            rewrite_type_expr(r, siblings);
                        }
                        rewrite_stmts(&mut rw_body, siblings, &mut shadowed);
                    }
                    self.fns.insert(
                        key.clone(),
                        FnDef {
                            attrs: attrs.clone(),
                            params: rw_params,
                            ret: rw_ret,
                            body: rw_body,
                            env: None,
                        },
                    );
                    if let Some(&id) = self.vm_fn_ids.get(&key) {
                        let chunks = std::sync::Arc::make_mut(&mut self.vm_chunks);
                        if id < chunks.len() {
                            chunks[id] = None;
                        }
                    } else {
                        let id = self.vm_fn_ids.len();
                        self.vm_fn_ids.insert(key.clone(), id);
                        let chunks = std::sync::Arc::make_mut(&mut self.vm_chunks);
                        chunks.push(None);
                    }
                    self.vm_dirty = true;
                    self.invalidate_vm_luts();
                    self.define_local(key.clone(), Value::BuiltinFn(format!("fn:{key}")));
                    // Phase 11 Step 5: register `@inverse(target)` pairs (both directions).
                    for attr in attrs {
                        if attr.name == "inverse" {
                            if let Some(arg) = attr.args.first() {
                                if let Expr::Ident(target_name) = &arg.value.node {
                                    let target_key = siblings
                                        .get(target_name)
                                        .cloned()
                                        .unwrap_or_else(|| ctx.key_for(target_name));
                                    self.inverse_pairs
                                        .insert(key.clone(), target_key.clone());
                                    self.inverse_pairs.insert(target_key, key.clone());
                                }
                            }
                        }
                    }
                    if let Some(ns_key) = current_ns_key {
                        if let Some(b) = ns_builders.get_mut(ns_key) {
                            b.insert_fn(name, &key);
                        }
                    }
                }
                TopDecl::TypeAlias { name, target, .. } => {
                    let key = ctx.key_for(name);
                    let rw_target = target.clone().map(|mut t| {
                        if !siblings.is_empty() {
                            rewrite_type_expr(&mut t, siblings);
                        }
                        t
                    });
                    if let Some(t) = &rw_target {
                        self.type_aliases.insert(key.clone(), t.clone());
                    }
                    if let Some(ns_key) = current_ns_key {
                        if let Some(b) = ns_builders.get_mut(ns_key) {
                            let desc = rw_target
                                .as_ref()
                                .map(format_type_expr)
                                .unwrap_or_else(|| name.clone());
                            b.insert_type_alias(name, Value::Str(desc));
                        }
                    }
                }
                TopDecl::SBox {
                    name,
                    param,
                    ret,
                    where_binds,
                    table,
                    body,
                    ..
                } => {
                    let key = ctx.key_for(name);
                    // DCL-12: defer table evaluation to the second pass so sibling
                    // constants are already registered and non-integer cells error.
                    let _ = table;
                    let mut rw_param = param.clone();
                    let mut rw_ret = ret.clone();
                    let mut rw_body = body.clone();
                    let mut rw_where = where_binds.clone();
                    if !siblings.is_empty() {
                        let mut shadowed = HashSet::new();
                        rewrite_param(&mut rw_param, siblings, &mut shadowed);
                        if let Some(r) = rw_ret.as_mut() {
                            rewrite_type_expr(r, siblings);
                        }
                        rewrite_stmts(&mut rw_body, siblings, &mut shadowed);
                        for (_, expr) in rw_where.iter_mut() {
                            rewrite_expr(expr, siblings, &HashSet::new());
                        }
                    }
                    self.sboxes.insert(
                        key.clone(),
                        SBoxDef {
                            param: rw_param,
                            ret: rw_ret,
                            where_binds: rw_where,
                            table: None,
                            body: rw_body,
                            env: None,
                        },
                    );
                    let val = Value::BuiltinFn(format!("sbox:{key}"));
                    self.define_local(key.clone(), val.clone());
                    if let Some(ns_key) = current_ns_key {
                        if let Some(b) = ns_builders.get_mut(ns_key) {
                            b.insert_sbox(name, val);
                        }
                    }
                }
                TopDecl::Enum { name, variants, .. } => {
                    let key = ctx.key_for(name);
                    let mut vmap = BTreeMap::new();
                    vmap.insert("__type".to_string(), Value::Str("Enum".to_string()));
                    vmap.insert("__name".to_string(), Value::Str(name.clone()));
                    let mut names = Vec::new();
                    for (vname, fields) in variants {
                        names.push(vname.clone());
                        if fields.is_empty() {
                            self.enum_nullary_variants.insert(vname.clone());
                            vmap.insert(
                                vname.clone(),
                                make_enum_variant(name, vname, Vec::new()),
                            );
                        } else {
                            vmap.insert(
                                vname.clone(),
                                Value::BuiltinFn(format!("ctor:{name}.{vname}")),
                            );
                        }
                    }
                    self.enums.insert(key.clone(), names);
                    let val = Value::Map(vmap);
                    self.define_local(key.clone(), val.clone());
                    if let Some(ns_key) = current_ns_key {
                        if let Some(b) = ns_builders.get_mut(ns_key) {
                            b.insert_enum(name, val);
                        }
                    }
                }
                TopDecl::Struct { name, fields, .. } => {
                    let key = ctx.key_for(name);
                    self.structs
                        .insert(key.clone(), fields.iter().map(|(f, _)| f.clone()).collect());
                    let mut ftypes = BTreeMap::new();
                    for (f, ty) in fields {
                        let mut rw_ty = ty.clone();
                        if !siblings.is_empty() {
                            rewrite_type_expr(&mut rw_ty, siblings);
                        }
                        ftypes.insert(f.clone(), rw_ty);
                    }
                    self.struct_field_types.insert(key.clone(), ftypes);
                    let val = Value::BuiltinFn(format!("struct:{key}"));
                    self.define_local(key.clone(), val.clone());
                    if let Some(ns_key) = current_ns_key {
                        if let Some(b) = ns_builders.get_mut(ns_key) {
                            b.insert_struct(name, val);
                        }
                    }
                }
                TopDecl::Protocol {
                    name,
                    params,
                    oracles,
                    body,
                    ..
                } => {
                    let key = ctx.key_for(name);
                    let mut rw_params = params.clone();
                    let mut rw_oracles = oracles.clone();
                    let mut rw_body = body.clone();
                    if !siblings.is_empty() {
                        let mut shadowed = HashSet::new();
                        rewrite_params(&mut rw_params, siblings, &mut shadowed);
                        for (oname, oexpr) in &mut rw_oracles {
                            rewrite_expr(oexpr, siblings, &shadowed);
                            shadowed.insert(oname.clone());
                        }
                        rewrite_proto_stmts(&mut rw_body, siblings, &mut shadowed);
                    }
                    self.protocols.insert(
                        key.clone(),
                        ProtocolDef {
                            name: key.clone(),
                            params: rw_params,
                            oracles: rw_oracles,
                            body: rw_body,
                            env: None,
                        },
                    );
                    self.define_local(key.clone(), Value::ProtocolRef(key.clone()));
                    if let Some(ns_key) = current_ns_key {
                        if let Some(b) = ns_builders.get_mut(ns_key) {
                            b.insert_protocol(name, &key);
                        }
                    }
                }
                TopDecl::Functionality {
                    name,
                    params,
                    parties,
                    state,
                    leakage,
                    body,
                    ..
                } => {
                    // Register message constructor tags used inside on input / deliver
                    for ps in body {
                        if let ProtoStmt::OnHandler {
                            args, body: hbody, ..
                        } = &ps.node
                        {
                            for a in args {
                                if let Expr::Call { callee, .. } = &a.node {
                                    if let Expr::Ident(cname) = &callee.node {
                                        if self.lookup_var(cname).is_none() {
                                            self.define_local(
                                                cname.clone(),
                                                Value::BuiltinFn(format!("tag:{cname}")),
                                            );
                                        }
                                    }
                                }
                            }
                            self.register_func_deliver_tags(hbody);
                        }
                    }

                    let key = ctx.key_for(name);
                    let mut rw_params = params.clone();
                    let mut rw_state = state.clone();
                    let mut rw_body = body.clone();
                    if !siblings.is_empty() {
                        let mut shadowed = HashSet::new();
                        rewrite_params(&mut rw_params, siblings, &mut shadowed);
                        for (sname, sexpr) in &mut rw_state {
                            rewrite_expr(sexpr, siblings, &shadowed);
                            shadowed.insert(sname.clone());
                        }
                        rewrite_func_proto_stmts(&mut rw_body, siblings, &mut shadowed);
                    }
                    self.functionalities.insert(
                        key.clone(),
                        FunctionalityDef {
                            name: key.clone(),
                            display_name: name.clone(),
                            params: rw_params,
                            parties: parties.clone(),
                            state: rw_state,
                            leakage: leakage.clone(),
                            body: rw_body,
                            env: None,
                        },
                    );
                    let func_val = make_functionality_value(name, &key, parties);
                    self.define_local(key.clone(), func_val.clone());
                    if let Some(ns_key) = current_ns_key {
                        if let Some(b) = ns_builders.get_mut(ns_key) {
                            b.insert_const(name, func_val);
                        }
                    }
                }
                TopDecl::ZkTx {
                    name,
                    public_params,
                    private_params,
                    state,
                    requires,
                    ..
                } => {
                    let key = ctx.key_for(name);
                    let mut rw_pub = public_params.clone();
                    let mut rw_priv = private_params.clone();
                    let mut rw_state = state.clone();
                    let mut rw_req = requires.clone();
                    if !siblings.is_empty() {
                        let mut shadowed = HashSet::new();
                        rewrite_params(&mut rw_pub, siblings, &mut shadowed);
                        rewrite_params(&mut rw_priv, siblings, &mut shadowed);
                        for (sname, sexpr) in &mut rw_state {
                            rewrite_expr(sexpr, siblings, &shadowed);
                            shadowed.insert(sname.clone());
                        }
                        rewrite_stmts(&mut rw_req, siblings, &mut shadowed);
                    }
                    self.zk_txs.insert(
                        key.clone(),
                        ZkTxDef {
                            name: key.clone(),
                            public_params: rw_pub,
                            private_params: rw_priv,
                            state: rw_state,
                            requires: rw_req,
                            env: None,
                        },
                    );
                    let val = Value::BuiltinFn(format!("zktx:{key}"));
                    self.define_local(key.clone(), val.clone());
                    if let Some(ns_key) = current_ns_key {
                        if let Some(b) = ns_builders.get_mut(ns_key) {
                            b.insert_const(name, val);
                        }
                    }
                }
                TopDecl::Stub {
                    name, ty, as_ideal, ..
                } => {
                    let key = ctx.key_for(name);
                    let rw_ty = ty.clone().map(|mut t| {
                        if !siblings.is_empty() {
                            rewrite_type_expr(&mut t, siblings);
                        }
                        t
                    });
                    let ideal = as_ideal
                        .as_ref()
                        .map(|e| e.node.id_string())
                        .unwrap_or_else(|| "RandomOracle".to_string());
                    self.stubs.insert(key.clone(), ideal);
                    if let Some(out_bytes) = self.extract_stub_output_bytes(rw_ty.as_ref()) {
                        self.stub_output_bytes.insert(key.clone(), out_bytes);
                    }
                    if self.extract_stub_returns_byte(rw_ty.as_ref()) {
                        self.stub_returns_byte.insert(key.clone());
                    }
                    let val = Value::BuiltinFn(format!("RO:{key}"));
                    self.define_local(key.clone(), val.clone());
                    if let Some(ns_key) = current_ns_key {
                        if let Some(b) = ns_builders.get_mut(ns_key) {
                            b.insert_stub(name, val);
                        }
                    }
                }
                TopDecl::Module {
                    name, params, body, ..
                } => {
                    let ns_key = ctx.key_for(name);
                    let child_ctx = ctx.enter_module(name);
                    let child_siblings =
                        collect_namespace_siblings(&child_ctx, params, body, siblings);
                    ns_builders.insert(ns_key.clone(), NamespaceBuilder::module(name));
                    self.register_decls_in_ctx(
                        body,
                        &child_ctx,
                        &child_siblings,
                        Some(&ns_key),
                        ns_builders,
                    );
                    let snap = ns_builders[&ns_key].snapshot();
                    self.modules.insert(ns_key.clone(), snap.clone());
                    self.define_local(ns_key.clone(), Value::Map(snap.clone()));
                    if let Some(parent_key) = current_ns_key {
                        if let Some(parent_b) = ns_builders.get_mut(parent_key) {
                            parent_b.insert_nested_namespace(name, snap);
                        }
                    }
                }
                TopDecl::Scheme {
                    name, params, body, ..
                } => {
                    let ns_key = ctx.key_for(name);
                    if is_functor_scheme_params_eval(params) {
                        self.scheme_functors
                            .insert(ns_key.clone(), (params.clone(), body.clone()));
                        self.scheme_functor_siblings
                            .insert(ns_key.clone(), siblings.clone());
                        ns_builders.insert(ns_key.clone(), NamespaceBuilder::scheme(name));
                        let mut snap = ns_builders[&ns_key].snapshot();
                        if ns_key != *name {
                            snap.insert("__functor_key".to_string(), Value::Str(ns_key.clone()));
                        }
                        self.define_local(ns_key.clone(), Value::Map(snap.clone()));
                        if let Some(parent_key) = current_ns_key {
                            if let Some(parent_b) = ns_builders.get_mut(parent_key) {
                                parent_b.insert_nested_namespace(name, snap);
                            }
                        }
                    } else {
                        let child_ctx = ctx.enter_scheme(name);
                        let child_siblings =
                            collect_namespace_siblings(&child_ctx, params, body, siblings);
                        ns_builders.insert(ns_key.clone(), NamespaceBuilder::scheme(name));
                        self.register_decls_in_ctx(
                            body,
                            &child_ctx,
                            &child_siblings,
                            Some(&ns_key),
                            ns_builders,
                        );
                        let snap = ns_builders[&ns_key].snapshot();
                        self.define_local(ns_key.clone(), Value::Map(snap.clone()));
                        if let Some(parent_key) = current_ns_key {
                            if let Some(parent_b) = ns_builders.get_mut(parent_key) {
                                parent_b.insert_nested_namespace(name, snap);
                            }
                        }
                    }
                }
                // D1: `impl` blocks are completely ignored at runtime and never leak bare functions.
                TopDecl::Impl { .. } => {}
                _ => {}
            }
        }
    }
}
