use super::emit_core::Codegen;
use super::ident::{mangle_rust_fn_name, mangle_rust_ident};
use super::types::{RustType, MAX_STACK_ARRAY_LEN};
use proofoven_syntax::{BinOp, Expr, UnaryOp};

impl Codegen {
    /// Evaluate an expression in a read-only/borrowed context (avoids cloning `Ident` / `Index`).
    pub(super) fn emit_expr_borrowed(
        &mut self,
        expr: &Expr,
        hint: Option<&RustType>,
    ) -> Result<(String, RustType), String> {
        match expr {
            Expr::Ident(name) => {
                let ty = self
                    .lookup_var(name)
                    .ok_or_else(|| format!("unknown identifier `{name}`"))?;
                Ok((mangle_rust_ident(name), ty))
            }
            Expr::Index { base, index } => {
                let (bc, bt) = self.emit_expr_borrowed(&base.node, None)?;
                let elem_ty = bt
                    .seq_elem()
                    .cloned()
                    .ok_or_else(|| "cannot index non-array value".to_string())?;
                let (ic, it) = self.emit_expr(&index.node, Some(&RustType::I64))?;
                if !it.is_int() {
                    return Err("index must be integer".to_string());
                }
                Ok((format!("({bc})[({ic}) as usize]"), elem_ty))
            }
            _ => self.emit_expr(expr, hint),
        }
    }

    pub(super) fn eval_static_i64_in_scope(&self, expr: &Expr) -> Option<i64> {
        match expr {
            Expr::Int(n) => i64::try_from(*n).ok(),
            Expr::Ident(name) => self.const_ints.get(name).copied(),
            Expr::Card(inner) => {
                if let Expr::Ident(name) = &inner.node {
                    self.lookup_var(name)?.fixed_len().map(|n| n as i64)
                } else {
                    None
                }
            }
            Expr::Call { callee, using, args } if using.is_empty() && args.len() == 1 => {
                if let Expr::Ident(cname) = &callee.node {
                    if cname == "len" {
                        if let Expr::Ident(vname) = &args[0].value.node {
                            return self.lookup_var(vname)?.fixed_len().map(|n| n as i64);
                        }
                    }
                }
                None
            }
            Expr::Binary { op, lhs, rhs } => {
                let l = self.eval_static_i64_in_scope(&lhs.node)?;
                let r = self.eval_static_i64_in_scope(&rhs.node)?;
                match op {
                    BinOp::Add => l.checked_add(r),
                    BinOp::Sub => l.checked_sub(r),
                    BinOp::Mul => l.checked_mul(r),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(super) fn emit_expr(
        &mut self,
        expr: &Expr,
        hint: Option<&RustType>,
    ) -> Result<(String, RustType), String> {
        match expr {
            Expr::Int(n) => {
                let v = i64::try_from(*n).map_err(|_| format!("integer literal out of i64 range: {n}"))?;
                if matches!(hint, Some(RustType::U8)) && (0..=255).contains(&v) {
                    Ok((format!("{v}u8"), RustType::U8))
                } else {
                    Ok((format!("{v}i64"), RustType::I64))
                }
            }
            Expr::Bool(b) => Ok((if *b { "true" } else { "false" }.to_string(), RustType::Bool)),
            Expr::Str(s) => Ok((format!("{:?}.to_string()", s), RustType::Str)),
            Expr::HexBytes(bytes) => {
                let parts: Vec<String> = bytes.iter().map(|b| format!("{b}u8")).collect();
                let want_arr = match hint {
                    Some(RustType::Array(e, n)) | Some(RustType::RefArray(e, n))
                        if **e == RustType::U8 && *n == bytes.len() =>
                    {
                        true
                    }
                    Some(RustType::Slice(e))
                        if **e == RustType::U8
                            && !bytes.is_empty()
                            && bytes.len() <= MAX_STACK_ARRAY_LEN =>
                    {
                        true
                    }
                    _ => false,
                };
                if want_arr {
                    Ok((
                        format!("[{}]", parts.join(", ")),
                        RustType::Array(Box::new(RustType::U8), bytes.len()),
                    ))
                } else {
                    Ok((
                        format!("vec![{}]", parts.join(", ")),
                        RustType::Vec(Box::new(RustType::U8)),
                    ))
                }
            }
            Expr::Ident(name) => {
                let ty = self
                    .lookup_var(name)
                    .ok_or_else(|| format!("unknown identifier `{name}`"))?;
                let rname = mangle_rust_ident(name);
                if ty.is_copy() {
                    Ok((rname, ty))
                } else {
                    Ok((format!("{rname}.clone()"), ty))
                }
            }
            Expr::Unary { op, expr: inner } => {
                let (ic, it) = self.emit_expr(&inner.node, None)?;
                match op {
                    UnaryOp::Neg => {
                        if !it.is_int() {
                            return Err("unary `-` requires integer".to_string());
                        }
                        let v = Self::as_i64_expr(ic, &it);
                        Ok((format!("(-({v}))"), RustType::I64))
                    }
                    UnaryOp::BitNot => {
                        if !it.is_int() {
                            return Err("unary `~` requires integer".to_string());
                        }
                        let v = Self::as_i64_expr(ic, &it);
                        Ok((format!("(!({v}))"), RustType::I64))
                    }
                    UnaryOp::Not => {
                        if it != RustType::Bool {
                            return Err("unary `not` requires Bool".to_string());
                        }
                        Ok((format!("(!({ic}))"), RustType::Bool))
                    }
                    UnaryOp::Inv => {
                        Err("postfix `^-1` codegen requires an explicit modular/field inverse".to_string())
                    }
                }
            }
            Expr::Binary { op, lhs, rhs } => self.emit_binary(*op, &lhs.node, &rhs.node),
            Expr::List(items) => {
                let elem_hint = hint.and_then(RustType::seq_elem);
                if items.is_empty() {
                    let et = elem_hint
                        .cloned()
                        .ok_or_else(|| "cannot infer element type of empty list".to_string())?;
                    return Ok((format!("Vec::<{}>::new()", et.to_rust_str()), RustType::Vec(Box::new(et))));
                }
                let mut codes = Vec::with_capacity(items.len());
                let mut types = Vec::with_capacity(items.len());
                for item in items {
                    let (c, t) = self.emit_expr(&item.node, elem_hint)?;
                    codes.push(c);
                    types.push(t);
                }
                let elem_ty = if let Some(eh) = elem_hint {
                    eh.clone()
                } else {
                    types[0].to_owned_value_type()
                };
                let coerced: Result<Vec<String>, String> = codes
                    .into_iter()
                    .zip(types.iter())
                    .map(|(c, t)| self.coerce(c, t, &elem_ty))
                    .collect();
                let coerced = coerced?;
                let emit_as_array = match hint {
                    Some(RustType::Array(_, n)) | Some(RustType::RefArray(_, n)) => *n == items.len(),
                    Some(RustType::Slice(_)) => RustType::fits_stack_array(&elem_ty, items.len(), false),
                    _ => false,
                };
                if emit_as_array {
                    Ok((
                        format!("[{}]", coerced.join(", ")),
                        RustType::Array(Box::new(elem_ty), items.len()),
                    ))
                } else {
                    Ok((
                        format!("vec![{}]", coerced.join(", ")),
                        RustType::Vec(Box::new(elem_ty)),
                    ))
                }
            }
            Expr::Tuple(items) => {
                let mut codes = Vec::with_capacity(items.len());
                let mut tys = Vec::with_capacity(items.len());
                for (i, item) in items.iter().enumerate() {
                    let h = match hint {
                        Some(RustType::Tuple(ts)) => ts.get(i),
                        _ => None,
                    };
                    let (c, t) = self.emit_expr(&item.node, h)?;
                    codes.push(c);
                    tys.push(t);
                }
                Ok((format!("({})", codes.join(", ")), RustType::Tuple(tys)))
            }
            Expr::Index { base, index } => {
                let (bc, bt) = self.emit_expr_borrowed(&base.node, None)?;
                let elem_ty = bt
                    .seq_elem()
                    .cloned()
                    .ok_or_else(|| "cannot index non-array value".to_string())?;
                let (ic, it) = self.emit_expr(&index.node, Some(&RustType::I64))?;
                if !it.is_int() {
                    return Err("index must be integer".to_string());
                }
                if elem_ty.is_copy() {
                    Ok((format!("({bc})[({ic}) as usize]"), elem_ty))
                } else {
                    Ok((format!("({bc})[({ic}) as usize].clone()"), elem_ty))
                }
            }
            Expr::Slice {
                base,
                start,
                end,
                inclusive,
            } => {
                if *inclusive && end.is_none() {
                    return Err("inclusive slice requires an end bound".to_string());
                }
                let (bc, bt) = self.emit_expr_borrowed(&base.node, None)?;
                let elem_ty = bt
                    .seq_elem()
                    .cloned()
                    .ok_or_else(|| "cannot slice non-array value".to_string())?;
                let s_code = match start {
                    Some(s) => {
                        let (sc, st) = self.emit_expr(&s.node, Some(&RustType::I64))?;
                        if !st.is_int() {
                            return Err("slice start must be integer".to_string());
                        }
                        format!("({sc}) as usize")
                    }
                    None => "0usize".to_string(),
                };
                let e_code = match end {
                    Some(e) => {
                        let (ec, et) = self.emit_expr(&e.node, Some(&RustType::I64))?;
                        if !et.is_int() {
                            return Err("slice end must be integer".to_string());
                        }
                        format!("({ec}) as usize")
                    }
                    None => String::new(),
                };
                let sep = if *inclusive { "..=" } else { ".." };
                Ok((
                    format!("({bc})[{s_code}{sep}{e_code}].to_vec()"),
                    RustType::Vec(Box::new(elem_ty)),
                ))
            }
            Expr::Card(inner) => {
                let (ic, it) = self.emit_expr_borrowed(&inner.node, None)?;
                match it {
                    RustType::Vec(_)
                    | RustType::Array(_, _)
                    | RustType::Slice(_)
                    | RustType::RefArray(_, _)
                    | RustType::Str => Ok((format!("(({ic}).len() as i64)"), RustType::I64)),
                    _ => Err("cardinality `|x|` requires array or string".to_string()),
                }
            }
            Expr::Call { callee, using, args } => {
                if !using.is_empty() {
                    return Err("`using` bindings are not supported in native Rust backend".to_string());
                }
                let name = match &callee.node {
                    Expr::Ident(n) => n.clone(),
                    _ => return Err("indirect/higher-order call not supported".to_string()),
                };
                if name == "Hex" && self.has_hex_import {
                    if args.len() != 1 || args[0].name.is_some() {
                        return Err("Hex() expects 1 positional string argument".to_string());
                    }
                    let arg_expr = match &args[0].value.node {
                        Expr::Str(s) => format!("{:?}", s),
                        _ => {
                            let (ac, at) = self.emit_expr_borrowed(&args[0].value.node, Some(&RustType::Str))?;
                            if at != RustType::Str {
                                return Err("Hex() argument must be a string".to_string());
                            }
                            format!("&({ac})")
                        }
                    };
                    return Ok((
                        format!("__po_hex({arg_expr})"),
                        RustType::Vec(Box::new(RustType::U8)),
                    ));
                }
                if name == "len" {
                    if args.len() != 1 || args[0].name.is_some() {
                        return Err("len() expects 1 positional argument".to_string());
                    }
                    let (ac, at) = self.emit_expr_borrowed(&args[0].value.node, None)?;
                    return match at {
                        RustType::Vec(_)
                        | RustType::Array(_, _)
                        | RustType::Slice(_)
                        | RustType::RefArray(_, _)
                        | RustType::Str => Ok((format!("(({ac}).len() as i64)"), RustType::I64)),
                        _ => Err("len() requires array or string".to_string()),
                    };
                }
                let sig = self
                    .fn_sigs
                    .get(&name)
                    .cloned()
                    .ok_or_else(|| format!("unsupported function call `{name}`"))?;
                if args.len() != sig.params.len() {
                    return Err(format!(
                        "function `{name}` expects {} args, got {}",
                        sig.params.len(),
                        args.len()
                    ));
                }
                let mut arg_codes = Vec::with_capacity(args.len());
                for (a, expected) in args.iter().zip(sig.params.iter()) {
                    if a.name.is_some() {
                        return Err("named arguments not supported in native Rust backend".to_string());
                    }
                    match expected {
                        RustType::Slice(elem) => {
                            let (ac, at) = self.emit_expr_borrowed(&a.value.node, Some(expected))?;
                            match &at {
                                RustType::Slice(a_el) if a_el == elem => arg_codes.push(ac),
                                RustType::Vec(a_el)
                                | RustType::Array(a_el, _)
                                | RustType::RefArray(a_el, _)
                                    if a_el == elem =>
                                {
                                    arg_codes.push(format!("&({ac})[..]"));
                                }
                                _ => {
                                    let (owned_c, owned_t) =
                                        self.emit_expr(&a.value.node, Some(&RustType::Vec(elem.clone())))?;
                                    let coerced =
                                        self.coerce(owned_c, &owned_t, &RustType::Vec(elem.clone()))?;
                                    arg_codes.push(format!("&({coerced})[..]"));
                                }
                            }
                        }
                        RustType::RefArray(elem, n) => {
                            let arr_hint = RustType::Array(elem.clone(), *n);
                            let (ac, at) = self.emit_expr_borrowed(&a.value.node, Some(&arr_hint))?;
                            match &at {
                                RustType::RefArray(a_el, m) if a_el == elem && m == n => {
                                    arg_codes.push(ac);
                                }
                                RustType::Array(a_el, m) if a_el == elem && m == n => {
                                    arg_codes.push(format!("&({ac})"));
                                }
                                _ => {
                                    let coerced = self.coerce(ac, &at, &arr_hint)?;
                                    arg_codes.push(format!("&({coerced})"));
                                }
                            }
                        }
                        _ => {
                            let (ac, at) = self.emit_expr(&a.value.node, Some(expected))?;
                            arg_codes.push(self.coerce(ac, &at, expected)?);
                        }
                    }
                }
                Ok((format!("{}({})", mangle_rust_fn_name(&name), arg_codes.join(", ")), sig.ret))
            }
            Expr::ListComp {
                elem,
                var,
                iter,
                filter,
            } => self.emit_list_comp(elem, var, iter, filter.as_deref(), hint),
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                let (cc, ct) = self.emit_expr(&cond.node, Some(&RustType::Bool))?;
                if ct != RustType::Bool {
                    return Err("if-expression condition must be Bool".to_string());
                }
                let (tc, tt) = self.emit_expr(&then_expr.node, hint)?;
                let (ec, et) = self.emit_expr(&else_expr.node, hint.or(Some(&tt)))?;
                let res_ty = hint.cloned().unwrap_or_else(|| tt.to_owned_value_type());
                let tc = self.coerce(tc, &tt, &res_ty)?;
                let ec = self.coerce(ec, &et, &res_ty)?;
                Ok((format!("(if {cc} {{ {tc} }} else {{ {ec} }})"), res_ty))
            }
            other => Err(format!("unsupported expression: {other:?}")),
        }
    }
}
