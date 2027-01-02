use super::analysis_collect::is_literal_or_const_pure;
use super::emit_core::Codegen;
use super::ident::mangle_rust_ident;
use super::types::RustType;
use proofoven_syntax::{BinOp, Expr, Pattern, Spanned};

impl Codegen {
    pub(super) fn emit_list_comp(
        &mut self,
        elem: &Spanned<Expr>,
        var: &Pattern,
        iter: &Spanned<Expr>,
        filter: Option<&Spanned<Expr>>,
        hint: Option<&RustType>,
    ) -> Result<(String, RustType), String> {
        let elem_hint = hint.and_then(RustType::seq_elem);
        let bind_name = match var {
            Pattern::Ident(n) => n.clone(),
            Pattern::Wildcard => "_".to_string(),
            _ => return Err("unsupported list comprehension pattern".to_string()),
        };
        let cbind_name = if bind_name == "_" {
            "_".to_string()
        } else {
            mangle_rust_ident(&bind_name)
        };

        // Fast path 1: Stack-allocated fixed-size array comprehension `[ expr | ... ]` (no filter)
        if filter.is_none() {
            if let Some(RustType::Array(target_elem_ty, target_len))
            | Some(RustType::RefArray(target_elem_ty, target_len)) = hint
            {
                if target_elem_ty.is_copy() {
                    if let Some(zero) = target_elem_ty.zero_literal() {
                        if let Expr::Range {
                            start,
                            end,
                            inclusive,
                        } = &iter.node
                        {
                            if let (Some(s), Some(e)) = (
                                self.eval_static_i64_in_scope(&start.node),
                                self.eval_static_i64_in_scope(&end.node),
                            ) {
                                let range_len = if *inclusive { e - s + 1 } else { e - s };
                                if range_len == *target_len as i64 {
                                    self.push_scope();
                                    if bind_name != "_" {
                                        self.define_var(&bind_name, RustType::I64);
                                    }
                                    let (ec, et) = self.emit_expr(&elem.node, Some(target_elem_ty))?;
                                    self.pop_scope();
                                    let coerced_elem = self.coerce(ec, &et, target_elem_ty)?;

                                    if bind_name == "_" && is_literal_or_const_pure(&elem.node, &self.const_ints) {
                                        return Ok((
                                            format!("[{coerced_elem}; {target_len}]"),
                                            RustType::Array(target_elem_ty.clone(), *target_len),
                                        ));
                                    }

                                    let arr_tmp = self.next_tmp();
                                    let op = if *inclusive { "..=" } else { ".." };
                                    let code = if s == 0 && !*inclusive && bind_name != "_" {
                                        format!(
                                            "{{ let mut {arr_tmp} = [{zero}; {target_len}]; for {cbind_name} in 0i64..{e}i64 {{ {arr_tmp}[({cbind_name}) as usize] = {coerced_elem}; }} {arr_tmp} }}"
                                        )
                                    } else {
                                        let idx_tmp = self.next_tmp();
                                        format!(
                                            "{{ let mut {arr_tmp} = [{zero}; {target_len}]; let mut {idx_tmp}: usize = 0; for {cbind_name} in {s}i64{op}{e}i64 {{ {arr_tmp}[{idx_tmp}] = {coerced_elem}; {idx_tmp} += 1; }} {arr_tmp} }}"
                                        )
                                    };
                                    return Ok((
                                        code,
                                        RustType::Array(target_elem_ty.clone(), *target_len),
                                    ));
                                }
                            }
                        } else {
                            let (ic, it) = self.emit_expr_borrowed(&iter.node, None)?;
                            if it.fixed_len() == Some(*target_len) {
                                if let Some(iter_elem_ty) = it.seq_elem().cloned() {
                                    self.push_scope();
                                    if bind_name != "_" {
                                        self.define_var(&bind_name, iter_elem_ty.clone());
                                    }
                                    let (ec, et) = self.emit_expr(&elem.node, Some(target_elem_ty))?;
                                    self.pop_scope();
                                    let coerced_elem = self.coerce(ec, &et, target_elem_ty)?;
                                    let src_tmp = self.next_tmp();
                                    let arr_tmp = self.next_tmp();
                                    let idx_tmp = self.next_tmp();
                                    let bind_line = if bind_name == "_" {
                                        format!("let _ = &{src_tmp}[{idx_tmp}]; ")
                                    } else if iter_elem_ty.is_copy() {
                                        format!("let {cbind_name} = {src_tmp}[{idx_tmp}]; ")
                                    } else {
                                        format!("let {cbind_name} = {src_tmp}[{idx_tmp}].clone(); ")
                                    };
                                    let code = format!(
                                        "{{ let {src_tmp} = &({ic}); let mut {arr_tmp} = [{zero}; {target_len}]; let mut {idx_tmp}: usize = 0; while {idx_tmp} < {target_len} {{ {bind_line}{arr_tmp}[{idx_tmp}] = {coerced_elem}; {idx_tmp} += 1; }} {arr_tmp} }}"
                                    );
                                    return Ok((
                                        code,
                                        RustType::Array(target_elem_ty.clone(), *target_len),
                                    ));
                                }
                            }
                        }
                    }
                }
            }
        }

        // Fast path 2: Unfiltered Vec comprehension -> single-allocation `vec![v; N]` or TrustedLen `.map().collect()`
        if filter.is_none() {
            if let Expr::Range {
                start,
                end,
                inclusive,
            } = &iter.node
            {
                if bind_name == "_" && is_literal_or_const_pure(&elem.node, &self.const_ints) {
                    if let (Some(s), Some(e)) = (
                        self.eval_static_i64_in_scope(&start.node),
                        self.eval_static_i64_in_scope(&end.node),
                    ) {
                        let range_len = if *inclusive { e - s + 1 } else { e - s };
                        if range_len >= 0 {
                            let (ec, et) = self.emit_expr(&elem.node, elem_hint)?;
                            let final_elem_ty =
                                elem_hint.cloned().unwrap_or_else(|| et.to_owned_value_type());
                            if final_elem_ty.is_copy() {
                                let coerced_elem = self.coerce(ec, &et, &final_elem_ty)?;
                                return Ok((
                                    format!("vec![{coerced_elem}; {}usize]", range_len as usize),
                                    RustType::Vec(Box::new(final_elem_ty)),
                                ));
                            }
                        }
                    }
                }
            }

            let (bind_name, iter_code, iter_elem_ty) = self.emit_for_header(var, &iter.node, None)?;
            let cbind_name = if bind_name == "_" {
                "_".to_string()
            } else {
                mangle_rust_ident(&bind_name)
            };
            self.push_scope();
            if bind_name != "_" {
                self.define_var(&bind_name, iter_elem_ty);
            }
            let (ec, et) = self.emit_expr(&elem.node, elem_hint)?;
            self.pop_scope();
            let final_elem_ty = elem_hint.cloned().unwrap_or_else(|| et.to_owned_value_type());
            let coerced_elem = self.coerce(ec, &et, &final_elem_ty)?;
            let code = format!(
                "({iter_code}).map(|{cbind_name}| {coerced_elem}).collect::<Vec<{}>>()",
                final_elem_ty.to_rust_str()
            );
            return Ok((code, RustType::Vec(Box::new(final_elem_ty))));
        }

        // General path: Filtered Vec comprehension (borrowing iterable with zero input clone)
        let (bind_name, iter_code, iter_elem_ty) = self.emit_for_header(var, &iter.node, None)?;
        let cbind_name = if bind_name == "_" {
            "_".to_string()
        } else {
            mangle_rust_ident(&bind_name)
        };
        self.push_scope();
        if bind_name != "_" {
            self.define_var(&bind_name, iter_elem_ty);
        }
        let Some(f) = filter else {
            self.pop_scope();
            return Err("internal error: missing filter expression".to_string());
        };
        let (fc, ft) = self.emit_expr(&f.node, Some(&RustType::Bool))?;
        if ft != RustType::Bool {
            self.pop_scope();
            return Err("list comprehension filter must be Bool".to_string());
        }
        let (ec, et) = self.emit_expr(&elem.node, elem_hint)?;
        self.pop_scope();
        let final_elem_ty = elem_hint.cloned().unwrap_or_else(|| et.to_owned_value_type());
        let coerced_elem = self.coerce(ec, &et, &final_elem_ty)?;
        let acc_tmp = self.next_tmp();
        let code = format!(
            "{{ let mut {acc_tmp}: Vec<{}> = Vec::new(); for {cbind_name} in {iter_code} {{ if {fc} {{ {acc_tmp}.push({coerced_elem}); }} }} {acc_tmp} }}",
            final_elem_ty.to_rust_str()
        );
        Ok((code, RustType::Vec(Box::new(final_elem_ty))))
    }

    pub(super) fn emit_binary(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
    ) -> Result<(String, RustType), String> {
        // Comparisons borrow both operands directly (eliminating `a.clone() == b.clone()`).
        if matches!(
            op,
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
        ) {
            let (lc, lt) = self.emit_expr_borrowed(lhs, None)?;
            let (rc, rt) = self.emit_expr_borrowed(rhs, None)?;
            let sym = match op {
                BinOp::Eq => "==",
                BinOp::Ne => "!=",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                _ => unreachable!(),
            };
            if lt.is_int() && rt.is_int() {
                let l = Self::as_i64_expr(lc, &lt);
                let r = Self::as_i64_expr(rc, &rt);
                return Ok((format!("(({l}) {sym} ({r}))"), RustType::Bool));
            }
            if lt == rt {
                if lt.is_copy() {
                    return Ok((format!("(({lc}) {sym} ({rc}))"), RustType::Bool));
                } else {
                    return Ok((format!("(&({lc}) {sym} &({rc}))"), RustType::Bool));
                }
            }
            if let (Some(le), Some(re)) = (lt.seq_elem(), rt.seq_elem()) {
                if le == re {
                    return Ok((format!("(&({lc})[..] {sym} &({rc})[..])"), RustType::Bool));
                }
            }
            return Err(format!(
                "cannot compare `{}` and `{}`",
                lt.to_rust_str(),
                rt.to_rust_str()
            ));
        }

        if op == BinOp::Concat {
            let (lc, lt) = self.emit_expr_borrowed(lhs, None)?;
            let (rc, rt) = self.emit_expr_borrowed(rhs, None)?;
            if let (Some(le), Some(re)) = (lt.seq_elem(), rt.seq_elem()) {
                if le == re {
                    let elem = le.clone();
                    let ext = if elem.is_copy() {
                        format!("({rc}).iter().copied()")
                    } else {
                        format!("({rc}).iter().cloned()")
                    };
                    let tmp = self.next_tmp();
                    return Ok((
                        format!("{{ let mut {tmp} = ({lc}).to_vec(); {tmp}.extend({ext}); {tmp} }}"),
                        RustType::Vec(Box::new(elem)),
                    ));
                }
            }
            return Err("concat `||` requires matching array operands".to_string());
        }

        let (lc, lt) = self.emit_expr(lhs, None)?;
        let (rc, rt) = self.emit_expr(rhs, None)?;

        match op {
            BinOp::Add
            | BinOp::Sub
            | BinOp::Mul
            | BinOp::Div
            | BinOp::Mod
            | BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::Xor
            | BinOp::Shl
            | BinOp::Shr
            | BinOp::RotL
            | BinOp::RotR => {
                if !lt.is_int() || !rt.is_int() {
                    return Err(format!("binary op {op:?} requires integer operands"));
                }
                let l = Self::as_i64_expr(lc, &lt);
                let r = Self::as_i64_expr(rc, &rt);
                let code = match op {
                    BinOp::Add => format!("__po_add({l}, {r})"),
                    BinOp::Sub => format!("__po_sub({l}, {r})"),
                    BinOp::Mul => format!("__po_mul({l}, {r})"),
                    BinOp::Div => format!("(({l}).div_euclid({r}))"),
                    BinOp::Mod => format!("(({l}).rem_euclid({r}))"),
                    BinOp::BitAnd => format!("(({l}) & ({r}))"),
                    BinOp::BitOr => format!("(({l}) | ({r}))"),
                    BinOp::Xor => format!("(({l}) ^ ({r}))"),
                    BinOp::Shl => {
                        if let Expr::Int(s) = rhs {
                            if (0..64).contains(s) {
                                format!("(({l}).wrapping_shl({s}u32))")
                            } else {
                                format!("__po_shl({l}, {r})")
                            }
                        } else {
                            format!("__po_shl({l}, {r})")
                        }
                    }
                    BinOp::Shr => {
                        if let Expr::Int(s) = rhs {
                            if (0..64).contains(s) {
                                format!("(({l}).wrapping_shr({s}u32))")
                            } else {
                                format!("__po_shr({l}, {r})")
                            }
                        } else {
                            format!("__po_shr({l}, {r})")
                        }
                    }
                    BinOp::RotL => format!("__po_rotl({l}, {r})"),
                    BinOp::RotR => format!("__po_rotr({l}, {r})"),
                    _ => unreachable!(),
                };
                Ok((code, RustType::I64))
            }
            BinOp::And | BinOp::Or => {
                if lt != RustType::Bool || rt != RustType::Bool {
                    return Err(format!("logical op {op:?} requires Bool operands"));
                }
                let sym = if op == BinOp::And { "&&" } else { "||" };
                Ok((format!("(({lc}) {sym} ({rc}))"), RustType::Bool))
            }
            other => Err(format!("unsupported binary op: {other:?}")),
        }
    }
}
