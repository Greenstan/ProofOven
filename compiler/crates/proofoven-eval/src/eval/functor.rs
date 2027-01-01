use super::rewrite_types::{NamespaceCtx, collect_namespace_siblings};
use super::session::EvalSession;
use crate::namespace::NamespaceBuilder;
use crate::value::Value;
use proofoven_syntax::{Param, TypeExpr};
use std::collections::{BTreeMap, BTreeSet};

fn is_scheme_kind_type_eval(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { path, args } if args.is_empty() && path.len() == 1 => {
            proofoven_syntax::keywords::is_scheme_kind(&path[0])
                || matches!(path[0].as_str(), "Aead" | "AEAD")
        }
        _ => false,
    }
}

pub(super) fn is_functor_scheme_params_eval(params: &[Param]) -> bool {
    !params.is_empty()
        && params
            .iter()
            .all(|p| !p.is_secparam && p.ty.as_ref().is_some_and(is_scheme_kind_type_eval))
}

impl EvalSession {
    // -----------------------------------------------------------------------
    // Slice 4: Generic Functor Scheme Instantiation (e.g. HybridPKE(K, D))
    // -----------------------------------------------------------------------

    pub(super) fn instantiate_functor_scheme(
        &mut self,
        functor_key: &str,
        display_name: &str,
        pos_args: Vec<Value>,
        named_args: Vec<(String, Value)>,
    ) -> Result<Value, String> {
        let (params, body) = self
            .scheme_functors
            .get(functor_key)
            .cloned()
            .ok_or_else(|| format!("unknown functor scheme: {display_name}"))?;
        let parent_siblings = self
            .scheme_functor_siblings
            .get(functor_key)
            .cloned()
            .unwrap_or_default();

        let total_args = pos_args.len() + named_args.len();
        if total_args != params.len() {
            return Err(format!(
                "functor scheme '{display_name}' expects {} scheme argument(s), got {total_args}",
                params.len()
            ));
        }

        let mut seen_named: BTreeSet<&str> = BTreeSet::new();
        for (k, _) in &named_args {
            if !params.iter().any(|p| p.name == *k) {
                return Err(format!(
                    "functor scheme '{display_name}': unknown named argument '{k}'"
                ));
            }
            if !seen_named.insert(k.as_str()) {
                return Err(format!(
                    "functor scheme '{display_name}': duplicate named argument '{k}'"
                ));
            }
        }

        let mut bound_args: Vec<(String, Value)> = Vec::with_capacity(params.len());
        for (i, p) in params.iter().enumerate() {
            let pos_v = pos_args.get(i);
            let named_v = named_args.iter().find(|(k, _)| k == &p.name).map(|(_, v)| v);
            if pos_v.is_some() && named_v.is_some() {
                return Err(format!(
                    "functor scheme '{display_name}': duplicate argument for parameter '{}'",
                    p.name
                ));
            }
            let arg_val = pos_v
                .or(named_v)
                .cloned()
                .ok_or_else(|| {
                    format!(
                        "functor scheme '{display_name}': missing argument for parameter '{}'",
                        p.name
                    )
                })?;
            if !matches!(arg_val, Value::Map(_)) {
                return Err(format!(
                    "functor scheme '{display_name}' parameter '{}' expects a scheme or primitive namespace, got {}",
                    p.name,
                    arg_val.type_name()
                ));
            }
            bound_args.push((p.name.clone(), arg_val));
        }

        let inst_id = self.next_functor_inst_id;
        self.next_functor_inst_id += 1;
        let inst_ns_name = format!("{display_name}__inst_{inst_id}");
        let inst_ctx = NamespaceCtx {
            module_path: Vec::new(),
            scheme: Some(inst_ns_name.clone()),
        };
        let inst_siblings =
            collect_namespace_siblings(&inst_ctx, &params, &body, &parent_siblings);

        // Temporarily switch to root scope (`scopes[0]`) so all mangled parameter bindings,
        // constants, and methods persist in root scope for both AST and VM execution even when
        // instantiation happens inside a function or test frame.
        let saved_scopes = self.scopes.split_off(1);
        let saved_frame_bases = std::mem::replace(&mut self.frame_bases, vec![0]);

        let inst_result = (|| -> Result<Value, String> {
            let mut ns_builders: BTreeMap<String, NamespaceBuilder> = BTreeMap::new();
            ns_builders.insert(inst_ns_name.clone(), NamespaceBuilder::scheme(display_name));

            for (pname, pval) in bound_args {
                let pkey = inst_ctx.key_for(&pname);
                self.define_local(pkey, pval.clone());
                if let Some(b) = ns_builders.get_mut(&inst_ns_name) {
                    b.insert_const(&pname, pval);
                }
            }

            self.register_decls_in_ctx(
                &body,
                &inst_ctx,
                &inst_siblings,
                Some(&inst_ns_name),
                &mut ns_builders,
            );
            self.sync_namespace_builder(&inst_ns_name, &ns_builders);

            for item in &body {
                self.eval_top_decl_in_ctx(
                    &item.node,
                    &inst_ctx,
                    &inst_siblings,
                    Some(&inst_ns_name),
                    &mut ns_builders,
                )
                .map_err(|cf| cf.into_error_string())?;
            }
            self.sync_namespace_builder(&inst_ns_name, &ns_builders);

            let mut snap = ns_builders
                .remove(&inst_ns_name)
                .map(NamespaceBuilder::build)
                .unwrap_or_default();
            snap.insert("__instantiated".to_string(), Value::Bool(true));
            Ok(Value::Map(snap))
        })();

        self.scopes.extend(saved_scopes);
        self.frame_bases = saved_frame_bases;
        inst_result
    }
}
