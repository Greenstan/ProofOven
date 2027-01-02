use super::analysis_collect::collect_mutated_vars_stmts;
use super::emit_core::Codegen;
use super::ident::mangle_rust_ident;
use super::types::RustType;
use proofoven_syntax::{Expr, Pattern, Stmt};
use std::collections::BTreeSet;

impl Codegen {
    pub(super) fn emit_stmt(
        &mut self,
        stmt: &Stmt,
        fn_ret: Option<&RustType>,
        indent: usize,
    ) -> Result<String, String> {
        let pad = "    ".repeat(indent);
        match stmt {
            Stmt::Assign { pattern, ty, value } => {
                let expected_ty = match ty {
                    Some(t) => Some(Self::lower_type(t)?),
                    None => None,
                };
                match pattern {
                    Pattern::Ident(name) => {
                        let rname = mangle_rust_ident(name);
                        let existing = if self.is_local_var(name) {
                            self.lookup_var(name)
                        } else {
                            None
                        };
                        if let Some(target_ty) = existing {
                            let (expr_code, expr_ty) = self.emit_expr(&value.node, Some(&target_ty))?;
                            let coerced = self.coerce(expr_code, &expr_ty, &target_ty)?;
                            Ok(format!("{pad}{rname} = {coerced};\n"))
                        } else {
                            let promoted = if expected_ty.is_none() {
                                self.lookup_promoted_local(name)
                            } else {
                                None
                            };
                            let target_hint = expected_ty.as_ref().or(promoted.as_ref());
                            let (expr_code, expr_ty) = self.emit_expr(&value.node, target_hint)?;
                            let target_ty = target_hint
                                .cloned()
                                .unwrap_or_else(|| expr_ty.to_owned_value_type());
                            let coerced = self.coerce(expr_code, &expr_ty, &target_ty)?;
                            self.define_var(name, target_ty.clone());
                            Ok(format!(
                                "{pad}let mut {rname}: {} = {coerced};\n",
                                target_ty.to_rust_str()
                            ))
                        }
                    }
                    Pattern::Wildcard => {
                        let (expr_code, _) = self.emit_expr(&value.node, expected_ty.as_ref())?;
                        Ok(format!("{pad}let _ = {expr_code};\n"))
                    }
                    Pattern::Index { base, index } => {
                        let base_ty = self
                            .lookup_var(base)
                            .ok_or_else(|| format!("unknown variable `{base}` in index assign"))?;
                        let (elem_ty, is_fixed_arr) = match base_ty {
                            RustType::Vec(e) => (*e, false),
                            RustType::Array(e, _) => (*e, true),
                            _ => {
                                return Err(format!(
                                    "cannot index-assign into non-array `{base}` of type {}",
                                    base_ty.to_rust_str()
                                ));
                            }
                        };
                        let (idx_code, idx_ty) = self.emit_expr(&index.node, Some(&RustType::I64))?;
                        if !idx_ty.is_int() {
                            return Err("index must be integer".to_string());
                        }
                        let (val_code, val_ty) = self.emit_expr(&value.node, Some(&elem_ty))?;
                        let coerced_val = self.coerce(val_code, &val_ty, &elem_ty)?;
                        let idx_tmp = self.next_tmp();
                        let val_tmp = self.next_tmp();
                        let rbase = mangle_rust_ident(base);
                        if is_fixed_arr {
                            Ok(format!(
                                "{pad}let {idx_tmp}: usize = ({idx_code}) as usize;\n{pad}let {val_tmp} = {coerced_val};\n{pad}{rbase}[{idx_tmp}] = {val_tmp};\n"
                            ))
                        } else {
                            Ok(format!(
                                "{pad}let {idx_tmp}: usize = ({idx_code}) as usize;\n{pad}let {val_tmp} = {coerced_val};\n{pad}__po_set_grow(&mut {rbase}, {idx_tmp}, {val_tmp});\n"
                            ))
                        }
                    }
                    Pattern::Tuple(pats) => {
                        let (expr_code, expr_ty) = self.emit_expr(&value.node, expected_ty.as_ref())?;
                        let elem_tys = match expr_ty {
                            RustType::Tuple(ref ts) if ts.len() == pats.len() => ts.clone(),
                            _ => return Err("tuple unpack pattern mismatch".to_string()),
                        };
                        let tmp = self.next_tmp();
                        let mut out = format!("{pad}let {tmp} = {expr_code};\n");
                        for (i, (p, t)) in pats.iter().zip(elem_tys.iter()).enumerate() {
                            match p {
                                Pattern::Ident(n) => {
                                    let rn = mangle_rust_ident(n);
                                    if self.is_local_var(n) {
                                        let target_ty = self
                                            .lookup_var(n)
                                            .ok_or_else(|| format!("missing local type for `{n}`"))?;
                                        let coerced = self.coerce(format!("{tmp}.{i}"), t, &target_ty)?;
                                        out.push_str(&format!("{pad}{rn} = {coerced};\n"));
                                    } else {
                                        let owned_t = t.to_owned_value_type();
                                        let coerced = self.coerce(format!("{tmp}.{i}"), t, &owned_t)?;
                                        self.define_var(n, owned_t.clone());
                                        out.push_str(&format!(
                                            "{pad}let mut {rn}: {} = {coerced};\n",
                                            owned_t.to_rust_str()
                                        ));
                                    }
                                }
                                Pattern::Wildcard => {}
                                _ => return Err("unsupported nested tuple unpack pattern".to_string()),
                            }
                        }
                        Ok(out)
                    }
                    other => Err(format!("unsupported assignment pattern: {other:?}")),
                }
            }
            Stmt::For { var, iter, body } => {
                let mut mutated = BTreeSet::new();
                collect_mutated_vars_stmts(body, &mut mutated);
                let (bind_name, iter_code, elem_ty) =
                    self.emit_for_header(var, &iter.node, Some(&mutated))?;
                let cbind = if bind_name == "_" {
                    "_".to_string()
                } else {
                    mangle_rust_ident(&bind_name)
                };
                let mut out = format!("{pad}for {cbind} in {iter_code} {{\n");
                self.push_scope();
                if bind_name != "_" {
                    self.define_var(&bind_name, elem_ty);
                }
                for s in body {
                    out.push_str(&self.emit_stmt(&s.node, fn_ret, indent + 1)?);
                }
                self.pop_scope();
                out.push_str(&format!("{pad}}}\n"));
                Ok(out)
            }
            Stmt::While { cond, body, .. } => {
                let (cond_code, cond_ty) = self.emit_expr(&cond.node, Some(&RustType::Bool))?;
                if cond_ty != RustType::Bool {
                    return Err("while condition must be Bool".to_string());
                }
                let mut out = format!("{pad}while {cond_code} {{\n");
                self.push_scope();
                for s in body {
                    out.push_str(&self.emit_stmt(&s.node, fn_ret, indent + 1)?);
                }
                self.pop_scope();
                out.push_str(&format!("{pad}}}\n"));
                Ok(out)
            }
            Stmt::Loop { body } => {
                let mut out = format!("{pad}loop {{\n");
                self.push_scope();
                for s in body {
                    out.push_str(&self.emit_stmt(&s.node, fn_ret, indent + 1)?);
                }
                self.pop_scope();
                out.push_str(&format!("{pad}}}\n"));
                Ok(out)
            }
            Stmt::Break(None) => Ok(format!("{pad}break;\n")),
            Stmt::Continue => Ok(format!("{pad}continue;\n")),
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let (cond_code, cond_ty) = self.emit_expr(&cond.node, Some(&RustType::Bool))?;
                if cond_ty != RustType::Bool {
                    return Err("if condition must be Bool".to_string());
                }
                let mut out = format!("{pad}if {cond_code} {{\n");
                self.push_scope();
                for s in then_branch {
                    out.push_str(&self.emit_stmt(&s.node, fn_ret, indent + 1)?);
                }
                self.pop_scope();
                if let Some(eb) = else_branch {
                    out.push_str(&format!("{pad}}} else {{\n"));
                    self.push_scope();
                    for s in eb {
                        out.push_str(&self.emit_stmt(&s.node, fn_ret, indent + 1)?);
                    }
                    self.pop_scope();
                }
                out.push_str(&format!("{pad}}}\n"));
                Ok(out)
            }
            Stmt::Return(expr_opt) => match expr_opt {
                Some(expr) => {
                    let (ec, et) = self.emit_expr(&expr.node, fn_ret)?;
                    let coerced = match fn_ret {
                        Some(rt) => self.coerce(ec, &et, rt)?,
                        None => ec,
                    };
                    Ok(format!("{pad}return {coerced};\n"))
                }
                None => Ok(format!("{pad}return;\n")),
            },
            Stmt::Assert { cond, msg } => {
                let (cond_code, cond_ty) = self.emit_expr(&cond.node, Some(&RustType::Bool))?;
                if cond_ty != RustType::Bool {
                    return Err("assert condition must be Bool".to_string());
                }
                match msg {
                    Some(m) => Ok(format!("{pad}assert!({cond_code}, {:?});\n", m)),
                    None => Ok(format!("{pad}assert!({cond_code});\n")),
                }
            }
            Stmt::Print(args) => {
                if args.is_empty() {
                    return Ok(format!("{pad}println!();\n"));
                }
                let mut fmts = Vec::with_capacity(args.len());
                let mut vals = Vec::with_capacity(args.len());
                for a in args {
                    let (code, ty) = self.emit_expr_borrowed(&a.node, None)?;
                    if ty == RustType::Str {
                        fmts.push("{}");
                    } else if ty == RustType::U8 {
                        fmts.push("0x{:02x}");
                    } else {
                        fmts.push("{:?}");
                    }
                    vals.push(code);
                }
                Ok(format!(
                    "{pad}println!(\"{}\", {});\n",
                    fmts.join(" "),
                    vals.join(", ")
                ))
            }
            Stmt::Expr(expr) => {
                // Handle `assert(...)` when parsed as a function call expression
                if let Expr::Call { callee, using, args } = &expr.node {
                    if using.is_empty() {
                        if let Expr::Ident(name) = &callee.node {
                            if name == "assert" && (args.len() == 1 || args.len() == 2) {
                                let (cc, ct) = self.emit_expr(&args[0].value.node, Some(&RustType::Bool))?;
                                if ct != RustType::Bool {
                                    return Err("assert condition must be Bool".to_string());
                                }
                                return Ok(format!("{pad}assert!({cc});\n"));
                            }
                        }
                    }
                }
                let (ec, _) = self.emit_expr(&expr.node, None)?;
                Ok(format!("{pad}{ec};\n"))
            }
            other => Err(format!("unsupported statement: {other:?}")),
        }
    }

    pub(super) fn as_i64_expr(code: String, ty: &RustType) -> String {
        if *ty == RustType::I64 {
            code
        } else {
            format!("(({code}) as i64)")
        }
    }

    fn root_ident_of_place(expr: &Expr) -> Option<&str> {
        match expr {
            Expr::Ident(name) => Some(name.as_str()),
            Expr::Index { base, .. } => Self::root_ident_of_place(&base.node),
            _ => None,
        }
    }

    pub(super) fn emit_for_header(
        &mut self,
        var: &Pattern,
        iter: &Expr,
        mutated_in_body: Option<&BTreeSet<String>>,
    ) -> Result<(String, String, RustType), String> {
        let bind_name = match var {
            Pattern::Ident(n) => n.clone(),
            Pattern::Wildcard => "_".to_string(),
            _ => return Err("unsupported for-loop pattern".to_string()),
        };
        match iter {
            Expr::Range {
                start,
                end,
                inclusive,
            } => {
                let (sc, st) = self.emit_expr(&start.node, Some(&RustType::I64))?;
                let (ec, et) = self.emit_expr(&end.node, Some(&RustType::I64))?;
                if !st.is_int() || !et.is_int() {
                    return Err("range bounds must be integers".to_string());
                }
                let op = if *inclusive { "..=" } else { ".." };
                let s = Self::as_i64_expr(sc, &st);
                let e = Self::as_i64_expr(ec, &et);
                Ok((bind_name, format!("{s}{op}{e}"), RustType::I64))
            }
            other => {
                let can_borrow = match (Self::root_ident_of_place(other), mutated_in_body) {
                    (Some(root), Some(mutated)) => !mutated.contains(root),
                    (Some(_), None) => true,
                    (None, _) => false,
                };
                if can_borrow {
                    let (ic, it) = self.emit_expr_borrowed(other, None)?;
                    let elem_ty = it
                        .seq_elem()
                        .cloned()
                        .ok_or_else(|| "for-loop iterable must be range or array".to_string())?;
                    let iter_code = if elem_ty.is_copy() {
                        format!("({ic}).iter().copied()")
                    } else {
                        format!("({ic}).iter().cloned()")
                    };
                    Ok((bind_name, iter_code, elem_ty))
                } else {
                    let (ic, it) = self.emit_expr(other, None)?;
                    let elem_ty = it
                        .seq_elem()
                        .cloned()
                        .ok_or_else(|| "for-loop iterable must be range or array".to_string())?;
                    let iter_code = if matches!(it, RustType::Slice(_) | RustType::RefArray(_, _)) {
                        if elem_ty.is_copy() {
                            format!("({ic}).iter().copied()")
                        } else {
                            format!("({ic}).iter().cloned()")
                        }
                    } else {
                        format!("({ic}).into_iter()")
                    };
                    Ok((bind_name, iter_code, elem_ty))
                }
            }
        }
    }
}
