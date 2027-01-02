use super::analysis_collect::eval_const_i64;
use super::ident::{mangle_rust_fn_name, mangle_rust_ident};
use super::types::{FnSig, PreparedFn, RustType};
use proofoven_syntax::{Expr, ImportItem, Spanned, Stmt, TypeExpr};
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct Codegen {
    pub(super) fn_sigs: BTreeMap<String, FnSig>,
    pub(super) consts: BTreeMap<String, RustType>,
    pub(super) const_ints: BTreeMap<String, i64>,
    pub(super) local_types: BTreeMap<String, BTreeMap<String, RustType>>,
    pub(super) cur_fn_key: String,
    pub(super) lut_fns: BTreeSet<String>,
    pub(super) recursive_fns: BTreeSet<String>,
    pub(super) scopes: Vec<BTreeMap<String, RustType>>,
    pub(super) has_hex_import: bool,
    pub(super) tmp_counter: usize,
}

impl Codegen {
    pub(super) fn new() -> Self {
        Self {
            fn_sigs: BTreeMap::new(),
            consts: BTreeMap::new(),
            const_ints: BTreeMap::new(),
            local_types: BTreeMap::new(),
            cur_fn_key: "__main__".to_string(),
            lut_fns: BTreeSet::new(),
            recursive_fns: BTreeSet::new(),
            scopes: Vec::new(),
            has_hex_import: false,
            tmp_counter: 0,
        }
    }

    pub(super) fn next_tmp(&mut self) -> String {
        let id = self.tmp_counter;
        self.tmp_counter += 1;
        format!("__po_tmp_{id}")
    }

    pub(super) fn push_scope(&mut self) {
        self.scopes.push(BTreeMap::new());
    }

    pub(super) fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    pub(super) fn lookup_var(&self, name: &str) -> Option<RustType> {
        for scope in self.scopes.iter().rev() {
            if let Some(ty) = scope.get(name) {
                return Some(ty.clone());
            }
        }
        self.consts.get(name).cloned()
    }

    pub(super) fn is_local_var(&self, name: &str) -> bool {
        self.scopes.iter().rev().any(|s| s.contains_key(name))
    }

    pub(super) fn define_var(&mut self, name: &str, ty: RustType) {
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name.to_string(), ty);
        }
    }

    pub(super) fn lookup_promoted_local(&self, name: &str) -> Option<RustType> {
        self.local_types
            .get(&self.cur_fn_key)
            .and_then(|m| m.get(name))
            .cloned()
    }

    pub(super) fn lower_type(ty: &TypeExpr) -> Result<RustType, String> {
        match ty {
            TypeExpr::Named { path, args } => {
                if path.len() != 1 || !args.is_empty() {
                    return Err(format!("unsupported named type `{}`", path.join(".")));
                }
                match path[0].as_str() {
                    "Byte" | "u8" => Ok(RustType::U8),
                    "Nat" | "Int" | "i64" | "u64" => Ok(RustType::I64),
                    "Bool" | "bool" => Ok(RustType::Bool),
                    "Str" | "String" => Ok(RustType::Str),
                    "BigInt" => Err(
                        "arbitrary-precision type `BigInt` cannot be lowered to fixed i64 without silent truncation; falling back to embedded-vm"
                            .to_string(),
                    ),
                    name if name.starts_with("Z_") => Err(format!(
                        "modular ring type `{name}` cannot be lowered to fixed i64 without losing modular semantics; falling back to embedded-vm"
                    )),
                    other => Err(format!("unsupported type `{other}`")),
                }
            }
            TypeExpr::Array { elem, .. } => {
                let inner = Self::lower_type(elem)?;
                Ok(RustType::Vec(Box::new(inner)))
            }
            TypeExpr::Tuple(elems) => {
                let mut out = Vec::with_capacity(elems.len());
                for e in elems {
                    out.push(Self::lower_type(e)?);
                }
                Ok(RustType::Tuple(out))
            }
            other => Err(format!("unsupported type expression: {other:?}")),
        }
    }

    pub(super) fn coerce(&self, code: String, actual: &RustType, expected: &RustType) -> Result<String, String> {
        if actual == expected {
            return Ok(code);
        }
        match (actual, expected) {
            (RustType::U8, RustType::I64) => Ok(format!("(({code}) as i64)")),
            (RustType::I64, RustType::U8) => Ok(format!("(({code}) as u8)")),
            (RustType::Array(a, _), RustType::Vec(b))
            | (RustType::Slice(a), RustType::Vec(b))
            | (RustType::RefArray(a, _), RustType::Vec(b)) => {
                if a == b {
                    Ok(format!("({code}).to_vec()"))
                } else {
                    let iter_item = if a.is_copy() {
                        format!("({code}).iter().copied()")
                    } else {
                        format!("({code}).iter().cloned()")
                    };
                    let inner = self.coerce("__po_x".to_string(), a, b)?;
                    Ok(format!(
                        "{iter_item}.map(|__po_x| {inner}).collect::<Vec<{}>>()",
                        b.to_rust_str()
                    ))
                }
            }
            (RustType::Vec(a), RustType::Vec(b)) => {
                let inner = self.coerce("__po_x".to_string(), a, b)?;
                Ok(format!(
                    "({code}).into_iter().map(|__po_x| {inner}).collect::<Vec<{}>>()",
                    b.to_rust_str()
                ))
            }
            (RustType::RefArray(a, n), RustType::Array(b, m)) if n == m => {
                if a == b && a.is_copy() {
                    Ok(format!("(*({code}))"))
                } else if let Some(z) = b.zero_literal() {
                    let elem_src = if a.is_copy() {
                        "__po_src[__po_k]".to_string()
                    } else {
                        "__po_src[__po_k].clone()".to_string()
                    };
                    let inner = self.coerce(elem_src, a, b)?;
                    Ok(format!(
                        "{{ let __po_src = {code}; let mut __po_dst = [{z}; {n}]; let mut __po_k: usize = 0; while __po_k < {n} {{ __po_dst[__po_k] = {inner}; __po_k += 1; }} __po_dst }}"
                    ))
                } else {
                    Err(format!(
                        "cannot coerce `{}` to `{}`",
                        actual.to_rust_str(),
                        expected.to_rust_str()
                    ))
                }
            }
            (RustType::Array(a, n), RustType::Array(b, m)) if n == m => {
                if let Some(z) = b.zero_literal() {
                    let elem_src = if a.is_copy() {
                        "__po_src[__po_k]".to_string()
                    } else {
                        "__po_src[__po_k].clone()".to_string()
                    };
                    let inner = self.coerce(elem_src, a, b)?;
                    Ok(format!(
                        "{{ let __po_src = {code}; let mut __po_dst = [{z}; {n}]; let mut __po_k: usize = 0; while __po_k < {n} {{ __po_dst[__po_k] = {inner}; __po_k += 1; }} __po_dst }}"
                    ))
                } else {
                    Err(format!(
                        "cannot coerce `{}` to `{}`",
                        actual.to_rust_str(),
                        expected.to_rust_str()
                    ))
                }
            }
            (RustType::Vec(a), RustType::Slice(b))
            | (RustType::Array(a, _), RustType::Slice(b))
            | (RustType::RefArray(a, _), RustType::Slice(b))
            | (RustType::Slice(a), RustType::Slice(b)) => {
                if a == b {
                    Ok(format!("&({code})[..]"))
                } else {
                    let as_vec = self.coerce(code, actual, &RustType::Vec(b.clone()))?;
                    Ok(format!("&({as_vec})[..]"))
                }
            }
            (RustType::Array(a, n), RustType::RefArray(b, m)) if n == m => {
                if a == b {
                    Ok(format!("&({code})"))
                } else {
                    let as_arr = self.coerce(code, actual, &RustType::Array(b.clone(), *m))?;
                    Ok(format!("&({as_arr})"))
                }
            }
            (RustType::RefArray(a, n), RustType::RefArray(b, m)) if n == m => {
                let as_arr = self.coerce(code, actual, &RustType::Array(b.clone(), *m))?;
                Ok(format!("&({as_arr})"))
            }
            (RustType::Tuple(as_), RustType::Tuple(bs)) if as_.len() == bs.len() => {
                let parts: Result<Vec<String>, String> = as_
                    .iter()
                    .zip(bs.iter())
                    .enumerate()
                    .map(|(i, (a, b))| self.coerce(format!("__po_t.{i}"), a, b))
                    .collect();
                let parts = parts?;
                Ok(format!("{{ let __po_t = {code}; ({}) }}", parts.join(", ")))
            }
            _ => Err(format!(
                "cannot coerce `{}` to `{}`",
                actual.to_rust_str(),
                expected.to_rust_str()
            )),
        }
    }

    pub(super) fn check_import(item: &ImportItem) -> Result<bool, String> {
        let joined = item.path.join(".");
        if joined == "std.text.Hex" && item.group.is_empty() && item.alias.is_none() {
            Ok(true)
        } else {
            Err(format!("unsupported import `{joined}`"))
        }
    }

    pub(super) fn emit_const(&mut self, name: &str, ty_ann: Option<&TypeExpr>, value: &Spanned<Expr>) -> Result<String, String> {
        let rust_name = mangle_rust_ident(name);
        if let Expr::HexBytes(bytes) = &value.node {
            if ty_ann.is_none() {
                let parts: Vec<String> = bytes.iter().map(|b| format!("{b}u8")).collect();
                let arr_ty = RustType::Array(Box::new(RustType::U8), bytes.len());
                self.consts.insert(name.to_string(), arr_ty.clone());
                return Ok(format!(
                    "const {rust_name}: {} = [{}];\n",
                    arr_ty.to_rust_str(),
                    parts.join(", ")
                ));
            }
        }
        let (code, val_ty) = self.emit_expr(&value.node, None)?;
        let (final_code, final_ty) = if let Some(ann) = ty_ann {
            let expected = Self::lower_type(ann)?;
            let c = self.coerce(code, &val_ty, &expected)?;
            (c, expected)
        } else if let RustType::Vec(elem) = &val_ty {
            if let Expr::List(items) = &value.node {
                let mut parts = Vec::with_capacity(items.len());
                for item in items {
                    let (ec, et) = self.emit_expr(&item.node, Some(elem))?;
                    parts.push(self.coerce(ec, &et, elem)?);
                }
                let arr_ty = RustType::Array(elem.clone(), items.len());
                self.consts.insert(name.to_string(), arr_ty.clone());
                return Ok(format!(
                    "const {rust_name}: {} = [{}];\n",
                    arr_ty.to_rust_str(),
                    parts.join(", ")
                ));
            }
            (code, val_ty)
        } else {
            (code, val_ty)
        };

        if matches!(final_ty, RustType::Vec(_) | RustType::Str) {
            return Err(format!("non-const top-level constant `{name}` of type {}", final_ty.to_rust_str()));
        }

        if let Some(v) = eval_const_i64(&value.node, &self.const_ints) {
            self.const_ints.insert(name.to_string(), v);
        }
        self.consts.insert(name.to_string(), final_ty.clone());
        Ok(format!(
            "const {rust_name}: {} = {final_code};\n",
            final_ty.to_rust_str()
        ))
    }

    pub(super) fn emit_fn(&mut self, func: &PreparedFn) -> Result<String, String> {
        let name = &func.name;
        let rust_fn_name = mangle_rust_fn_name(name);
        let sig = self
            .fn_sigs
            .get(name)
            .cloned()
            .ok_or_else(|| format!("missing signature for fn `{name}`"))?;

        let prev_key = std::mem::replace(&mut self.cur_fn_key, name.clone());
        let is_lut = self.lut_fns.contains(name);
        let is_recursive = self.recursive_fns.contains(name);

        let mut param_strs = Vec::with_capacity(func.params.len());
        self.push_scope();
        for (p, ty) in func.params.iter().zip(sig.params.iter()) {
            let rust_param = mangle_rust_ident(&p.name);
            self.define_var(&p.name, ty.clone());
            if matches!(ty, RustType::Slice(_) | RustType::RefArray(_, _)) {
                param_strs.push(format!("{rust_param}: {}", ty.to_rust_str()));
            } else {
                param_strs.push(format!("mut {rust_param}: {}", ty.to_rust_str()));
            }
        }

        let mut body_out = String::new();
        let body_len = func.body.len();
        for (i, stmt) in func.body.iter().enumerate() {
            let is_last = i + 1 == body_len;
            if is_last && sig.ret != RustType::Unit {
                if let Stmt::Expr(expr) = &stmt.node {
                    let (ec, et) = self.emit_expr(&expr.node, Some(&sig.ret))?;
                    let coerced = self.coerce(ec, &et, &sig.ret)?;
                    body_out.push_str(&format!("    {coerced}\n"));
                    continue;
                }
            }
            let s_code = self.emit_stmt(&stmt.node, Some(&sig.ret), 1)?;
            body_out.push_str(&s_code);
        }

        self.pop_scope();
        self.cur_fn_key = prev_key;

        let mut out = String::new();
        if is_lut {
            let p_name = mangle_rust_ident(&func.params[0].name);
            let p_ty = &sig.params[0];
            let r_ty = &sig.ret;
            let zero = r_ty
                .zero_literal()
                .ok_or_else(|| format!("LUT return type `{}` has no zero literal", r_ty.to_rust_str()))?;
            let impl_name = format!("__po_lut_impl_{rust_fn_name}");

            out.push_str(&format!(
                "fn {impl_name}({}) -> {} {{\n",
                param_strs.join(", "),
                r_ty.to_rust_str()
            ));
            out.push_str(&body_out);
            out.push_str("}\n\n");

            let (arg_cast, idx_expr) = match p_ty {
                RustType::U8 => ("__po_i as u8", format!("({p_name}) as usize")),
                RustType::I64 => ("__po_i as i64", format!("(({p_name}) & 255i64) as usize")),
                _ => {
                    return Err(format!(
                        "unsupported LUT param type `{}` for `{name}`",
                        p_ty.to_rust_str()
                    ));
                }
            };
            out.push_str("#[inline(always)]\n");
            out.push_str(&format!(
                "fn {rust_fn_name}({p_name}: {}) -> {} {{\n",
                p_ty.to_rust_str(),
                r_ty.to_rust_str()
            ));
            out.push_str(&format!(
                "    static __PO_LUT: std::sync::OnceLock<[{}; 256]> = std::sync::OnceLock::new();\n",
                r_ty.to_rust_str()
            ));
            out.push_str("    let __po_tbl = __PO_LUT.get_or_init(|| {\n");
            out.push_str(&format!("        let mut __po_arr = [{zero}; 256];\n"));
            out.push_str("        let mut __po_i: usize = 0;\n");
            out.push_str("        while __po_i < 256 {\n");
            out.push_str(&format!(
                "            __po_arr[__po_i] = {impl_name}({arg_cast});\n"
            ));
            out.push_str("            __po_i += 1;\n");
            out.push_str("        }\n");
            out.push_str("        __po_arr\n");
            out.push_str("    });\n");
            out.push_str(&format!("    __po_tbl[{idx_expr}]\n"));
            out.push_str("}\n\n");
        } else {
            if !is_recursive {
                out.push_str("#[inline(always)]\n");
            }
            out.push_str(&format!(
                "fn {rust_fn_name}({}) -> {} {{\n",
                param_strs.join(", "),
                sig.ret.to_rust_str()
            ));
            out.push_str(&body_out);
            out.push_str("}\n\n");
        }
        Ok(out)
    }
}
