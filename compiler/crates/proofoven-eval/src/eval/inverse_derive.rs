use super::session::EvalSession;
use super::types::FnDef;
use crate::stdlib::{value_key_string, values_equal};
use crate::value::Value;
use proofoven_ir::names::display_from_any_internal;
use proofoven_syntax::TypeExpr;
use std::collections::BTreeMap;

impl EvalSession {
    fn build_derive_context(&self) -> proofoven_ir::invert::DeriveContext {
        use proofoven_ir::invert::{DeriveContext, FnDecl};
        let mut ctx = DeriveContext::default();
        for (k, def) in &self.fns {
            let decl = FnDecl {
                name: k.clone(),
                attrs: def.attrs.clone(),
                params: def.params.clone(),
                ret: def.ret.clone(),
                body: def.body.clone(),
                cost: None,
                decreases: None,
            };
            ctx.functions.insert(k.clone(), decl);
            let display = display_from_any_internal(k);
            if display != *k {
                if !ctx.functions.contains_key(&display) {
                    ctx.functions.insert(display, ctx.functions.get(k).unwrap().clone());
                }
            }
        }
        for k in self.sboxes.keys() {
            ctx.sboxes.insert(k.clone());
            let display = display_from_any_internal(k);
            if display != *k {
                ctx.sboxes.insert(display);
            }
        }
        for (k, expr) in &self.const_exprs {
            ctx.consts.insert(k.clone(), expr.clone());
            if let Some(spec) = self.gf_desc_from_expr(&expr.node) {
                ctx.gf_fields.insert(k.clone(), spec);
            }
        }
        ctx.type_aliases = self.type_aliases.clone();
        ctx
    }

    fn try_derive_inverse_call(
        &mut self,
        target: &Value,
        wrt_name: &str,
        wrt_ty: &Option<TypeExpr>,
        args: &[Value],
        _display: &str,
    ) -> Result<Option<Value>, String> {
        let Value::BuiltinFn(tag) = target else {
            return Ok(None);
        };
        let Some(key) = tag.strip_prefix("fn:") else {
            return Ok(None);
        };
        if self.inverse_pairs.contains_key(key) {
            return Ok(None);
        }
        let Some(def) = self.fns.get(key).cloned() else {
            return Ok(None);
        };
        if def.attrs.iter().any(|a| a.name == "one_way") {
            return Ok(None);
        }
        let cache_key = format!("{key}|{wrt_name}");
        if let Some(internal) = self.derived_inverses.get(&cache_key).cloned() {
            if self.fns.contains_key(&internal) {
                let callee = Value::BuiltinFn(format!("fn:{internal}"));
                let out = self.invoke_value(&callee, args.to_vec(), Vec::new(), Vec::new())?;
                return Ok(Some(out));
            }
        }
        let decl = proofoven_ir::invert::FnDecl {
            name: key.to_string(),
            attrs: def.attrs.clone(),
            params: def.params.clone(),
            ret: def.ret.clone(),
            body: def.body.clone(),
            cost: None,
            decreases: None,
        };
        let ctx = self.build_derive_context();
        match proofoven_ir::invert::derive_inverse(&decl, wrt_name, &ctx) {
            Ok(derived) => {
                let internal = format!("__po_derived_inv_{}", self.derived_inverses.len());
                let new_def = FnDef {
                    attrs: derived.attrs,
                    params: derived.params,
                    ret: derived.ret,
                    body: derived.body,
                    env: None,
                };
                self.fns.insert(internal.clone(), new_def);
                self.derived_inverses.insert(cache_key, internal.clone());
                let callee = Value::BuiltinFn(format!("fn:{internal}"));
                let out = self.invoke_value(&callee, args.to_vec(), Vec::new(), Vec::new())?;
                Ok(Some(out))
            }
            Err(err) => {
                if self.has_small_tab_domain(wrt_ty.as_ref()) {
                    Ok(None)
                } else {
                    Err(format!(
                        "{} (and parameter `{wrt_name}` has no small finite domain for tabulation; supported: Byte, Bool, Bits(n <= 16), Z(n)/Z_n with n <= 2^16)",
                        err.message()
                    ))
                }
            }
        }
    }

    pub(super) fn invoke_inverse_value(
        &mut self,
        inv_target: &Value,
        wrt: &Option<String>,
        remap: &Option<Vec<usize>>,
        display: &str,
        pos_args: Vec<Value>,
        named_args: Vec<(String, Value)>,
    ) -> Result<Value, String> {
        let target = inv_target.clone();
        if let Some(remap) = remap {
            let n = self
                .target_param_count(&target)
                .unwrap_or(remap.len());
            if pos_args.len() != remap.len() {
                return Err(format!(
                    "inverse `{display}` expects {} argument(s), got {}",
                    remap.len(),
                    pos_args.len()
                ));
            }
            let mut args = vec![Value::Unit; n];
            let mut filled = vec![false; n];
            for (i, v) in pos_args.into_iter().enumerate() {
                let j = remap[i];
                if j >= n || filled[j] {
                    return Err(format!(
                        "inverse `{display}` has an invalid argument mapping"
                    ));
                }
                args[j] = v;
                filled[j] = true;
            }
            let mut extra_named = Vec::new();
            let target_param_names: Vec<String> = match &target {
                Value::BuiltinFn(tag) if tag.starts_with("fn:") => self
                    .fns
                    .get(&tag[3..])
                    .map(|d| d.params.iter().map(|p| p.name.clone()).collect())
                    .unwrap_or_default(),
                Value::BuiltinFn(tag) if tag.starts_with("sbox:") => self
                    .sboxes
                    .get(&tag[5..])
                    .map(|d| vec![d.param.name.clone()])
                    .unwrap_or_default(),
                Value::Closure { params, .. } => params.iter().map(|p| p.name.clone()).collect(),
                _ => Vec::new(),
            };
            for (k, v) in named_args {
                if let Some(j) = target_param_names.iter().position(|n| n == &k) {
                    if j < n && !filled[j] {
                        args[j] = v;
                        filled[j] = true;
                    } else {
                        return Err(format!(
                            "duplicate or unknown argument `{k}` for inverse `{display}`"
                        ));
                    }
                } else {
                    extra_named.push((k, v));
                }
            }
            if filled.iter().any(|f| !f) {
                return Err(format!(
                    "inverse `{display}` is missing required argument(s)"
                ));
            }
            return self.invoke_value(&target, args, extra_named, Vec::new());
        }

        let params = self.target_params_for(&target)?;
        let wrt_idx = match wrt {
            Some(name) => params
                .iter()
                .position(|(n, _)| n == name)
                .ok_or_else(|| {
                    format!(
                        "E_NOT_INVERTIBLE: function `{display}` has no parameter named `{name}` (parameters: [{}])",
                        params
                            .iter()
                            .map(|(n, _)| n.as_str())
                            .collect::<Vec<_>>()
                            .join(", ")
                    )
                })?,
            None => {
                if params.is_empty() {
                    return Err(format!(
                        "E_NOT_INVERTIBLE: zero-argument function `{display}` has no wrt parameter to invert"
                    ));
                }
                0
            }
        };
        let wrt_name = params[wrt_idx].0.clone();
        let mut args = vec![Value::Unit; params.len()];
        let mut filled = vec![false; params.len()];
        if pos_args.len() > params.len() {
            return Err(format!(
                "inverse `{display}` expects at most {} argument(s), got {}",
                params.len(),
                pos_args.len()
            ));
        }
        for (i, v) in pos_args.into_iter().enumerate() {
            args[i] = v;
            filled[i] = true;
        }
        for (k, v) in named_args {
            let Some(j) = params.iter().position(|(n, _)| n == &k) else {
                return Err(format!(
                    "unknown named argument '{k}' for inverse `{display}`"
                ));
            };
            if filled[j] {
                return Err(format!(
                    "duplicate argument for parameter '{}' in inverse `{display}`",
                    k
                ));
            }
            args[j] = v;
            filled[j] = true;
        }
        if filled.iter().any(|f| !f) {
            return Err(format!(
                "inverse `{display}` is missing required argument(s)"
            ));
        }
        let target_key = value_key_string(&target);
        let bound_keys: Vec<String> = (0..params.len())
            .filter(|i| *i != wrt_idx)
            .map(|i| value_key_string(&args[i]))
            .collect();
        let cache_key = format!("{}|{}|{}", target_key, wrt_idx, bound_keys.join(","));
        // Phase 11 Step 6: Tier C static derivation (before Tier B fallback for
        // functions whose wrt domain is not tabulatable).
        if let Some(result) = self.try_derive_inverse_call(
            &target,
            &wrt_name,
            &params[wrt_idx].1,
            &args,
            display,
        )? {
            return Ok(result);
        }
        let table = if let Some(existing) = self.inverse_tables.get(&cache_key) {
            existing.clone()
        } else {
            let wrt_ty = params[wrt_idx].1.clone();
            let domain = self.finite_domain_values(wrt_ty.as_ref(), display, &wrt_name)?;
            let mut table: BTreeMap<String, Value> = BTreeMap::new();
            for d in domain {
                let mut call_args = args.clone();
                call_args[wrt_idx] = d.clone();
                let out = self.invoke_value(&target, call_args, Vec::new(), Vec::new())?;
                let out_key = value_key_string(&out);
                if let Some(prev) = table.get(&out_key) {
                    if !values_equal(prev, &d) {
                        return Err(format!(
                            "E_NOT_INVERTIBLE: function `{display}` is not injective on parameter `{wrt_name}`: inputs {} and {} both map to {}",
                            prev.to_display_string(),
                            d.to_display_string(),
                            out.to_display_string()
                        ));
                    }
                } else {
                    table.insert(out_key, d);
                }
            }
            self.inverse_tables.insert(cache_key, table.clone());
            table
        };
        let out_arg = &args[wrt_idx];
        let out_key = value_key_string(out_arg);
        match table.get(&out_key) {
            Some(input) => Ok(input.clone()),
            None => Err(format!(
                "E_NOT_INVERTIBLE: inverse of `{display}` has no preimage for output {} on parameter `{wrt_name}`",
                out_arg.to_display_string()
            )),
        }
    }
}
