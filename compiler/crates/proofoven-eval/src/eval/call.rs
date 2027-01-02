use super::session::EvalSession;
use super::types::{ControlFlow, MAX_TREE_CALL_DEPTH};
use super::value_helpers::make_bound_protocol;
use crate::namespace::{NAMESPACE_NAME_KEY, NAMESPACE_TYPE_KEY, NamespaceKind};
use crate::stdlib::{self, crypto, math, value_to_bigint};
use crate::value::Value;
use proofoven_syntax::{BinOp, CallArg, Expr, LambdaBody, Param, Spanned};
use std::collections::BTreeMap;

impl EvalSession {
    #[inline(never)]
    fn eval_call_field_shortcut(
        &mut self,
        base: &Spanned<Expr>,
        field: &str,
        args: &[CallArg],
    ) -> Result<Value, ControlFlow> {
        if args.is_empty() {
            let bv = self.eval_expr_cf(base)?;
            return self.eval_field(bv, field);
        }
        let bv = self.eval_expr_cf(base)?;
        let arg0 = self.eval_expr_cf(&args[0].value)?;
        if matches!(bv, Value::List(_) | Value::Bytes(_) | Value::Matrix { .. }) {
            if let Some(res) = super::builtins_override::try_call_builtin_override(
                field,
                &[bv.clone(), arg0.clone()],
                &[],
                self,
            ) {
                return res.map_err(ControlFlow::Error);
            }
            return stdlib::call_builtin(field, &[bv, arg0], &[], self).map_err(ControlFlow::Error);
        }
        let method = self.eval_field(bv, field)?;
        self.invoke_value(&method, vec![arg0], Vec::new(), Vec::new())
            .map_err(ControlFlow::Error)
    }

    fn extract_threshold_literal(expr: &Spanned<Expr>) -> Option<(i128, i128)> {
        if let Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } = &expr.node
        {
            // Left-associative parse of `t-of-n`: `(t - of) - n`.
            if let (
                Expr::Binary {
                    op: BinOp::Sub,
                    lhs: inner_l,
                    rhs: inner_r,
                },
                Expr::Int(n),
            ) = (&lhs.node, &rhs.node)
            {
                if let (Expr::Int(t), Expr::Ident(id)) = (&inner_l.node, &inner_r.node) {
                    if id == "of" {
                        return Some((*t, *n));
                    }
                }
            }
            // Defensive alternative for right-associative `t - (of - n)`.
            if let (
                Expr::Int(t),
                Expr::Binary {
                    op: BinOp::Sub,
                    lhs: inner_l,
                    rhs: inner_r,
                },
            ) = (&lhs.node, &rhs.node)
            {
                if let (Expr::Ident(id), Expr::Int(n)) = (&inner_l.node, &inner_r.node) {
                    if id == "of" {
                        return Some((*t, *n));
                    }
                }
            }
        }
        None
    }

    fn eval_threshold_exp_args(&mut self, args: &[CallArg]) -> Result<Vec<Value>, ControlFlow> {
        let mut out = Vec::with_capacity(args.len().max(1));
        if let Some(a0) = args.first() {
            out.push(self.eval_expr_cf(&a0.value)?);
        } else {
            out.push(crypto::ristretto255_namespace());
        }
        if args.len() >= 2 {
            if let Some((t, n)) = Self::extract_threshold_literal(&args[1].value) {
                out.push(Value::Str(format!("{t}-of-{n}")));
            } else {
                out.push(self.eval_expr_cf(&args[1].value)?);
            }
            for arg in &args[2..] {
                out.push(self.eval_expr_cf(&arg.value)?);
            }
        }
        Ok(out)
    }

    #[cold]
    #[inline(never)]
    fn try_eval_call_threshold_exp(
        &mut self,
        callee: &Spanned<Expr>,
        args: &[CallArg],
    ) -> Result<Option<Value>, ControlFlow> {
        let cv = self.eval_expr_cf(callee)?;
        if matches!(&cv, Value::BuiltinFn(n) if n == "ElGamal.ThresholdExp") {
            let vals = self.eval_threshold_exp_args(args)?;
            let out = crypto::call("ElGamal.ThresholdExp", &vals, &[], self)
                .unwrap_or_else(|| Err("ElGamal.ThresholdExp builtin missing".to_string()))
                .map_err(ControlFlow::Error)?;
            return Ok(Some(out));
        }
        Ok(None)
    }

    #[cold]
    #[inline(never)]
    fn eval_call_threshold_exp(&mut self, args: &[CallArg]) -> Result<Value, ControlFlow> {
        let vals = self.eval_threshold_exp_args(args)?;
        crypto::call("ElGamal.ThresholdExp", &vals, &[], self)
            .unwrap_or_else(|| Err("ElGamal.ThresholdExp builtin missing".to_string()))
            .map_err(ControlFlow::Error)
    }

    #[inline(never)]
    fn eval_call_prepare(
        &mut self,
        callee: &Spanned<Expr>,
        using: &[(String, Spanned<Expr>)],
        args: &[CallArg],
    ) -> Result<(Box<Value>, Vec<Value>, Vec<(String, Value)>, Vec<(String, Value)>), ControlFlow> {
        let callee_val = Box::new(self.eval_expr_cf(callee)?);
        let mut using_vals = Vec::with_capacity(using.len());
        for (k, vexpr) in using {
            using_vals.push((k.clone(), self.eval_expr_cf(vexpr)?));
        }
        let mut pos_args = Vec::with_capacity(args.len());
        let mut named_args = Vec::new();
        for a in args {
            let v = self.eval_expr_cf(&a.value)?;
            if let Some(n) = &a.name {
                named_args.push((n.clone(), v));
            } else {
                pos_args.push(v);
            }
        }
        Ok((callee_val, pos_args, named_args, using_vals))
    }

    #[inline(never)]
    pub(super) fn eval_call(
        &mut self,
        callee: &Spanned<Expr>,
        using: &[(String, Spanned<Expr>)],
        args: &[CallArg],
    ) -> Result<Value, ControlFlow> {
        // Intercept method calls like `.len()`, `.to_hex()`, `.map(f)`, `.map2d(f)`, `.map_deep(f)`
        if let Expr::Field { base, field } = &callee.node {
            if using.is_empty()
                && ((args.is_empty() && matches!(field.as_str(), "len" | "to_hex"))
                    || (args.len() == 1
                        && args[0].name.is_none()
                        && matches!(field.as_str(), "map" | "map2d" | "map_deep")))
            {
                return self.eval_call_field_shortcut(base, field, args);
            }
            // Special handling for `ElGamal.ThresholdExp(G, 2-of-2)` where `2-of-2` is declarative threshold syntax
            if field == "ThresholdExp" {
                if let Some(v) = self.try_eval_call_threshold_exp(callee, args)? {
                    return Ok(v);
                }
            }
        }

        let (callee_val, pos_args, named_args, using_vals) =
            self.eval_call_prepare(callee, using, args)?;

        if matches!(callee_val.as_ref(), Value::BuiltinFn(n) if n == "ElGamal.ThresholdExp") {
            return self.eval_call_threshold_exp(args);
        }

        // Fast path for direct user function calls: avoids an extra `invoke_value` stack frame.
        if using_vals.is_empty() {
            if let Value::BuiltinFn(ref name) = *callee_val {
                if let Some(fname) = name.strip_prefix("fn:") {
                    return self
                        .exec_user_fn(fname, &pos_args, &named_args)
                        .map_err(ControlFlow::Error);
                }
            }
        }

        self.invoke_value(&callee_val, pos_args, named_args, using_vals)
            .map_err(ControlFlow::Error)
    }

    #[cold]
    #[inline(never)]
    pub(super) fn invoke_closure(
        &mut self,
        params: &[Param],
        body: &LambdaBody,
        captured: &BTreeMap<String, Value>,
        pos_args: &[Value],
        named_args: &[(String, Value)],
    ) -> Result<Value, String> {
        if self.call_depth >= MAX_TREE_CALL_DEPTH {
            return Err(format!(
                "maximum recursion depth exceeded ({MAX_TREE_CALL_DEPTH})"
            ));
        }
        self.call_depth += 1;
        self.push_frame();
        for (k, v) in captured {
            self.define_local(k.clone(), v.clone());
        }
        if let Err(e) = self.bind_params(params, pos_args, named_args) {
            self.pop_frame();
            self.call_depth -= 1;
            return Err(e);
        }
        let res = match body {
            LambdaBody::Expr(e) => self.eval_expr_cf(e),
            LambdaBody::Block(stmts) => self.eval_block_cf(stmts),
        };
        self.pop_frame();
        self.call_depth -= 1;
        match res {
            Ok(v) | Err(ControlFlow::Return(v)) => Ok(v),
            Err(other) => Err(other.into_error_string()),
        }
    }

    #[cold]
    #[inline(never)]
    pub(super) fn invoke_protocol_ref(
        &mut self,
        pname: &str,
        pos_args: Vec<Value>,
        named_args: Vec<(String, Value)>,
        using_vals: Vec<(String, Value)>,
    ) -> Result<Value, String> {
        let mut bound_params = BTreeMap::new();
        for (k, v) in &named_args {
            if !k.contains('.') {
                bound_params.insert(k.clone(), v.clone());
            }
        }
        let has_party_inputs = named_args.iter().any(|(k, _)| k.contains('.'));
        let mut bound_using = BTreeMap::new();
        for (k, v) in using_vals {
            bound_using.insert(k, v);
        }
        // If called only with `using` or protocol-level config params (no party inputs), return curried BoundProtocol
        if !has_party_inputs && (!bound_using.is_empty() || !bound_params.is_empty()) {
            return Ok(make_bound_protocol(pname, bound_params, bound_using));
        }
        let using_vec: Vec<(String, Value)> = bound_using.into_iter().collect();
        self.exec_protocol(pname, &bound_params, pos_args, named_args, using_vec)
            .map_err(|e| e.into_error_string())
    }

    #[cold]
    #[inline(never)]
    pub(super) fn invoke_map_value(
        &mut self,
        m: &BTreeMap<String, Value>,
        pos_args: Vec<Value>,
        named_args: Vec<(String, Value)>,
        using_vals: Vec<(String, Value)>,
    ) -> Result<Value, String> {
        // CallableNamespace (e.g., Alpha26("HELLO"), Hex("DEADBEEF"), Utf8("abc"), Byte(x))
        if let Some(Value::Str(target)) = m.get("__call") {
            return stdlib::call_builtin(target, &pos_args, &named_args, self);
        }
        // Bound method on Value::Lattice (e.g., L.lll(delta = 0.99), L.cvp(t))
        if matches!(m.get("__type"), Some(Value::Str(t)) if t == "LatticeMethod") {
            let method = m
                .get("__method")
                .and_then(|v| v.as_str().ok())
                .ok_or("invalid LatticeMethod: missing __method")?;
            let Some(Value::Lattice(lat)) = m.get("__self") else {
                return Err("invalid LatticeMethod: missing __self Lattice".to_string());
            };
            return stdlib::lattice::call_method(lat, method, &pos_args, &named_args, self);
        }
        // First-class GF(2^n) field constructor: F(x)
        if matches!(m.get("__type"), Some(Value::Str(t)) if t == "GFField") {
            let arg = pos_args
                .first()
                .ok_or("GF field constructor expects 1 argument")?;
            let deg = m.get("deg").ok_or("GFField missing deg")?.as_i128()? as u8;
            let poly = m.get("poly").ok_or("GFField missing poly")?.as_i128()? as u64;
            return math::coerce_to_gf(arg, deg, poly);
        }
        // First-class Z(n) modular ring constructor: Zn(x)
        if matches!(m.get("__type"), Some(Value::Str(t)) if t == "ModRing") {
            let arg = pos_args
                .first()
                .ok_or("Z(n) ring constructor expects 1 argument")?;
            let modulus = value_to_bigint(m.get("modulus").ok_or("ModRing missing modulus")?)?;
            return math::coerce_to_mod_int(arg, &modulus);
        }
        // BoundProtocol (curried protocol call: `SimpleOT(G = ...)(using H = ...)(S.m0 = ...)`)
        if matches!(m.get("__type"), Some(Value::Str(t)) if t == "BoundProtocol") {
            let pname = m
                .get("__name")
                .and_then(|v| v.as_str().ok())
                .ok_or("invalid BoundProtocol")?
                .to_string();
            let mut bound_params = match m.get("params") {
                Some(Value::Map(pm)) => pm.clone(),
                _ => BTreeMap::new(),
            };
            let mut bound_using = match m.get("using") {
                Some(Value::Map(um)) => um.clone(),
                _ => BTreeMap::new(),
            };
            for (k, v) in using_vals {
                bound_using.insert(k, v);
            }
            let has_party_inputs = named_args.iter().any(|(k, _)| k.contains('.'));
            if !has_party_inputs {
                for (k, v) in &named_args {
                    bound_params.insert(k.clone(), v.clone());
                }
                if !bound_using.is_empty() && pos_args.is_empty() {
                    // Still waiting for party inputs call if protocol takes inputs
                    return Ok(make_bound_protocol(&pname, bound_params, bound_using));
                }
                if pos_args.is_empty() && !named_args.is_empty() {
                    return Ok(make_bound_protocol(&pname, bound_params, bound_using));
                }
            }
            let using_vec: Vec<(String, Value)> = bound_using.into_iter().collect();
            return self
                .exec_protocol(&pname, &bound_params, pos_args, named_args, using_vec)
                .map_err(|e| e.into_error_string());
        }
        // PRO-13: Executable Functionality declarations and instances
        if matches!(m.get("__type"), Some(Value::Str(t)) if t == "Functionality") {
            let fkey = m
                .get("__key")
                .or_else(|| m.get("__name"))
                .and_then(|v| v.as_str().ok())
                .ok_or("invalid Functionality: missing __key")?
                .to_string();
            let has_party_inputs = named_args.iter().any(|(k, _)| k.contains('.'));
            if has_party_inputs {
                return self.exec_functionality_call(&fkey, pos_args, named_args);
            }
            return self.init_functionality_instance(&fkey, &pos_args, &named_args);
        }
        if matches!(m.get("__type"), Some(Value::Str(t)) if t == "FunctionalityInstance") {
            let id = m
                .get("__id")
                .ok_or("invalid FunctionalityInstance: missing __id")?
                .as_i128()? as u64;
            let has_party_inputs = named_args.iter().any(|(k, _)| k.contains('.'));
            if has_party_inputs {
                return self.exec_functionality_instance_named_inputs(id, named_args);
            }
            if pos_args.len() == 2 {
                return self.exec_functionality_input(id, &pos_args, &named_args);
            }
            return Err(
                "functionality instance call expects `(Party.Input = val, ...)` or `(party, msg)`"
                    .to_string(),
            );
        }
        // DCL-09 / Slice 4: Functor scheme instantiation vs deferred value-parameterized schemes.
        if let Some(Value::Str(t)) = m.get(NAMESPACE_TYPE_KEY) {
            if t == NamespaceKind::Scheme.type_tag() {
                let sname = m
                    .get(NAMESPACE_NAME_KEY)
                    .and_then(|v| v.as_str().ok())
                    .unwrap_or("<scheme>")
                    .to_string();
                if m.get("__instantiated") == Some(&Value::Bool(true)) {
                    return Err(format!(
                        "scheme instance '{sname}' is already instantiated and cannot be called"
                    ));
                }
                let functor_key = m
                    .get("__functor_key")
                    .or_else(|| m.get(NAMESPACE_NAME_KEY))
                    .and_then(|v| v.as_str().ok())
                    .unwrap_or(&sname)
                    .to_string();
                if self.scheme_functors.contains_key(&functor_key) {
                    return self.instantiate_functor_scheme(
                        &functor_key,
                        &sname,
                        pos_args,
                        named_args,
                    );
                }
                return Err(format!(
                    "parameterized scheme instantiation is not yet supported: '{sname}(...)'"
                ));
            }
            if t == NamespaceKind::Module.type_tag() {
                let mname = m
                    .get(NAMESPACE_NAME_KEY)
                    .and_then(|v| v.as_str().ok())
                    .unwrap_or("<module>");
                return Err(format!(
                    "parameterized module instantiation is not yet supported: '{mname}(...)'"
                ));
            }
        }
        Err(format!("map value is not callable: {m:?}"))
    }
}
