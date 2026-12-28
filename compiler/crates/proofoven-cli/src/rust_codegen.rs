//! Stage B: Pure `#![forbid(unsafe_code)]` Native Rust transpiler.
//!
//! Transpiles pure, typed `.oven` programs into zero-dependency standalone
//! Rust source code that compiles directly with `rustc --edition=2021 -C opt-level=3`.
//! Programs using protocol/cryptographic-game/probabilistic/FFI constructs
//! outside this subset return `Err(reason)` so `cook.rs` transparently falls
//! back to the embedded `proofoven-eval` runner.

use proofoven_syntax::{
    BinOp, Expr, ImportItem, Param, Pattern, SourceFile, Spanned, Stmt, TopDecl, TypeExpr, UnaryOp,
};
use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

const MAX_STACK_ARRAY_LEN: usize = 256;
const MAX_STACK_ARRAY_BYTES: usize = 2048;
const MAX_LUT_LOOP_ITERS: i64 = 4096;
const MAX_LUT_WHILE_BOUND: i64 = 65536;

/// Minimal static type representation for generated Rust code.
#[derive(Debug, Clone, PartialEq, Eq)]
enum RustType {
    U8,
    I64,
    Bool,
    Str,
    Vec(Box<RustType>),
    Array(Box<RustType>, usize),
    Slice(Box<RustType>),
    RefArray(Box<RustType>, usize),
    Tuple(Vec<RustType>),
    Unit,
}

impl RustType {
    fn is_int(&self) -> bool {
        matches!(self, RustType::U8 | RustType::I64)
    }

    fn is_copy(&self) -> bool {
        match self {
            RustType::U8
            | RustType::I64
            | RustType::Bool
            | RustType::Unit
            | RustType::Slice(_)
            | RustType::RefArray(_, _) => true,
            RustType::Str | RustType::Vec(_) => false,
            RustType::Array(elem, _) => elem.is_copy(),
            RustType::Tuple(elems) => elems.iter().all(RustType::is_copy),
        }
    }

    fn seq_elem(&self) -> Option<&RustType> {
        match self {
            RustType::Vec(e)
            | RustType::Array(e, _)
            | RustType::Slice(e)
            | RustType::RefArray(e, _) => Some(e),
            _ => None,
        }
    }

    fn fixed_len(&self) -> Option<usize> {
        match self {
            RustType::Array(_, n) | RustType::RefArray(_, n) => Some(*n),
            _ => None,
        }
    }

    fn zero_literal(&self) -> Option<String> {
        match self {
            RustType::U8 => Some("0u8".to_string()),
            RustType::I64 => Some("0i64".to_string()),
            RustType::Bool => Some("false".to_string()),
            RustType::Unit => Some("()".to_string()),
            RustType::Array(elem, n) => elem.zero_literal().map(|z| format!("[{z}; {n}]")),
            RustType::Tuple(elems) => {
                let mut parts = Vec::with_capacity(elems.len());
                for e in elems {
                    parts.push(e.zero_literal()?);
                }
                Some(format!("({})", parts.join(", ")))
            }
            RustType::Str | RustType::Vec(_) | RustType::Slice(_) | RustType::RefArray(_, _) => {
                None
            }
        }
    }

    fn flat_bytes(&self) -> Option<usize> {
        match self {
            RustType::U8 | RustType::Bool => Some(1),
            RustType::I64 => Some(8),
            RustType::Unit => Some(0),
            RustType::Array(elem, n) => elem.flat_bytes().and_then(|b| b.checked_mul(*n)),
            RustType::Tuple(elems) => {
                let mut total = 0usize;
                for e in elems {
                    total = total.checked_add(e.flat_bytes()?)?;
                }
                Some(total)
            }
            RustType::Str | RustType::Vec(_) | RustType::Slice(_) | RustType::RefArray(_, _) => {
                None
            }
        }
    }

    fn impls_default(&self) -> bool {
        match self {
            RustType::U8 | RustType::I64 | RustType::Bool | RustType::Str | RustType::Vec(_) | RustType::Unit => {
                true
            }
            RustType::Array(elem, n) => *n <= 32 && elem.impls_default(),
            RustType::Tuple(elems) => elems.len() <= 12 && elems.iter().all(RustType::impls_default),
            RustType::Slice(_) | RustType::RefArray(_, _) => false,
        }
    }

    /// Convert a borrowed parameter type into an owned local value type.
    fn to_owned_value_type(&self) -> RustType {
        match self {
            RustType::Slice(elem) => RustType::Vec(elem.clone()),
            RustType::RefArray(elem, n) => RustType::Array(elem.clone(), *n),
            other => other.clone(),
        }
    }

    fn fits_stack_array(elem: &RustType, len: usize, inside_vec: bool) -> bool {
        if len == 0 || len > MAX_STACK_ARRAY_LEN {
            return false;
        }
        if inside_vec && (len > 32 || !elem.impls_default()) {
            return false;
        }
        if !elem.is_copy() || elem.zero_literal().is_none() {
            return false;
        }
        matches!(
            elem.flat_bytes().and_then(|b| b.checked_mul(len)),
            Some(total) if total <= MAX_STACK_ARRAY_BYTES
        )
    }

    fn to_rust_str(&self) -> String {
        match self {
            RustType::U8 => "u8".to_string(),
            RustType::I64 => "i64".to_string(),
            RustType::Bool => "bool".to_string(),
            RustType::Str => "String".to_string(),
            RustType::Vec(elem) => format!("Vec<{}>", elem.to_rust_str()),
            RustType::Array(elem, n) => format!("[{}; {n}]", elem.to_rust_str()),
            RustType::Slice(elem) => format!("&[{}]", elem.to_rust_str()),
            RustType::RefArray(elem, n) => format!("&[{}; {n}]", elem.to_rust_str()),
            RustType::Tuple(elems) => {
                if elems.is_empty() {
                    "()".to_string()
                } else {
                    let parts: Vec<String> = elems.iter().map(RustType::to_rust_str).collect();
                    format!("({})", parts.join(", "))
                }
            }
            RustType::Unit => "()".to_string(),
        }
    }
}

#[derive(Debug, Clone)]
struct FnSig {
    params: Vec<RustType>,
    ret: RustType,
}

struct PreparedFn {
    name: String,
    params: Vec<Param>,
    declared_params: Vec<RustType>,
    declared_ret: RustType,
    body: Vec<Spanned<Stmt>>,
    is_constant_time: bool,
}

/// Static analysis results shared across codegen.
struct ProgramAnalysis {
    fn_sigs: HashMap<String, FnSig>,
    local_types: HashMap<String, HashMap<String, RustType>>,
    lut_fns: HashSet<String>,
    recursive_fns: HashSet<String>,
    const_ints: HashMap<String, i64>,
}

struct Codegen {
    fn_sigs: HashMap<String, FnSig>,
    consts: HashMap<String, RustType>,
    const_ints: HashMap<String, i64>,
    local_types: HashMap<String, HashMap<String, RustType>>,
    cur_fn_key: String,
    lut_fns: HashSet<String>,
    recursive_fns: HashSet<String>,
    scopes: Vec<HashMap<String, RustType>>,
    has_hex_import: bool,
    tmp_counter: usize,
}

impl Codegen {
    fn new() -> Self {
        Self {
            fn_sigs: HashMap::new(),
            consts: HashMap::new(),
            const_ints: HashMap::new(),
            local_types: HashMap::new(),
            cur_fn_key: "__main__".to_string(),
            lut_fns: HashSet::new(),
            recursive_fns: HashSet::new(),
            scopes: Vec::new(),
            has_hex_import: false,
            tmp_counter: 0,
        }
    }

    fn next_tmp(&mut self) -> String {
        let id = self.tmp_counter;
        self.tmp_counter += 1;
        format!("__po_tmp_{id}")
    }

    fn push_scope(&mut self) {
        self.scopes.push(HashMap::new());
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    fn lookup_var(&self, name: &str) -> Option<RustType> {
        for scope in self.scopes.iter().rev() {
            if let Some(ty) = scope.get(name) {
                return Some(ty.clone());
            }
        }
        self.consts.get(name).cloned()
    }

    fn is_local_var(&self, name: &str) -> bool {
        self.scopes.iter().rev().any(|s| s.contains_key(name))
    }

    fn define_var(&mut self, name: &str, ty: RustType) {
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name.to_string(), ty);
        }
    }

    fn lookup_promoted_local(&self, name: &str) -> Option<RustType> {
        self.local_types
            .get(&self.cur_fn_key)
            .and_then(|m| m.get(name))
            .cloned()
    }

    fn lower_type(ty: &TypeExpr) -> Result<RustType, String> {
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

    fn coerce(&self, code: String, actual: &RustType, expected: &RustType) -> Result<String, String> {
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

    fn check_import(item: &ImportItem) -> Result<bool, String> {
        let joined = item.path.join(".");
        if joined == "std.text.Hex" && item.group.is_empty() && item.alias.is_none() {
            Ok(true)
        } else {
            Err(format!("unsupported import `{joined}`"))
        }
    }

    fn emit_const(&mut self, name: &str, ty_ann: Option<&TypeExpr>, value: &Spanned<Expr>) -> Result<String, String> {
        if let Expr::HexBytes(bytes) = &value.node {
            if ty_ann.is_none() {
                let parts: Vec<String> = bytes.iter().map(|b| format!("{b}u8")).collect();
                let arr_ty = RustType::Array(Box::new(RustType::U8), bytes.len());
                self.consts.insert(name.to_string(), arr_ty.clone());
                return Ok(format!(
                    "const {name}: {} = [{}];\n",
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
                    "const {name}: {} = [{}];\n",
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
            "const {name}: {} = {final_code};\n",
            final_ty.to_rust_str()
        ))
    }

    fn emit_fn(&mut self, func: &PreparedFn) -> Result<String, String> {
        let name = &func.name;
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
            self.define_var(&p.name, ty.clone());
            if matches!(ty, RustType::Slice(_) | RustType::RefArray(_, _)) {
                param_strs.push(format!("{}: {}", p.name, ty.to_rust_str()));
            } else {
                param_strs.push(format!("mut {}: {}", p.name, ty.to_rust_str()));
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
                    writeln!(&mut body_out, "    {coerced}").unwrap();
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
            let p_name = &func.params[0].name;
            let p_ty = &sig.params[0];
            let r_ty = &sig.ret;
            let zero = r_ty
                .zero_literal()
                .ok_or_else(|| format!("LUT return type `{}` has no zero literal", r_ty.to_rust_str()))?;
            let impl_name = format!("__po_lut_impl_{name}");

            writeln!(
                &mut out,
                "fn {impl_name}({}) -> {} {{",
                param_strs.join(", "),
                r_ty.to_rust_str()
            )
            .unwrap();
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
            writeln!(&mut out, "#[inline(always)]").unwrap();
            writeln!(
                &mut out,
                "fn {name}({p_name}: {}) -> {} {{",
                p_ty.to_rust_str(),
                r_ty.to_rust_str()
            )
            .unwrap();
            writeln!(
                &mut out,
                "    static __PO_LUT: std::sync::OnceLock<[{}; 256]> = std::sync::OnceLock::new();",
                r_ty.to_rust_str()
            )
            .unwrap();
            writeln!(&mut out, "    let __po_tbl = __PO_LUT.get_or_init(|| {{").unwrap();
            writeln!(&mut out, "        let mut __po_arr = [{zero}; 256];").unwrap();
            writeln!(&mut out, "        let mut __po_i: usize = 0;").unwrap();
            writeln!(&mut out, "        while __po_i < 256 {{").unwrap();
            writeln!(
                &mut out,
                "            __po_arr[__po_i] = {impl_name}({arg_cast});"
            )
            .unwrap();
            writeln!(&mut out, "            __po_i += 1;").unwrap();
            writeln!(&mut out, "        }}").unwrap();
            writeln!(&mut out, "        __po_arr").unwrap();
            writeln!(&mut out, "    }});").unwrap();
            writeln!(&mut out, "    __po_tbl[{idx_expr}]").unwrap();
            writeln!(&mut out, "}}\n").unwrap();
        } else {
            if !is_recursive {
                writeln!(&mut out, "#[inline(always)]").unwrap();
            }
            writeln!(
                &mut out,
                "fn {name}({}) -> {} {{",
                param_strs.join(", "),
                sig.ret.to_rust_str()
            )
            .unwrap();
            out.push_str(&body_out);
            out.push_str("}\n\n");
        }
        Ok(out)
    }

    fn emit_stmt(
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
                        let existing = if self.is_local_var(name) {
                            self.lookup_var(name)
                        } else {
                            None
                        };
                        if let Some(target_ty) = existing {
                            let (expr_code, expr_ty) = self.emit_expr(&value.node, Some(&target_ty))?;
                            let coerced = self.coerce(expr_code, &expr_ty, &target_ty)?;
                            Ok(format!("{pad}{name} = {coerced};\n"))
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
                                "{pad}let mut {name}: {} = {coerced};\n",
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
                        if is_fixed_arr {
                            Ok(format!(
                                "{pad}let {idx_tmp}: usize = ({idx_code}) as usize;\n{pad}let {val_tmp} = {coerced_val};\n{pad}{base}[{idx_tmp}] = {val_tmp};\n"
                            ))
                        } else {
                            Ok(format!(
                                "{pad}let {idx_tmp}: usize = ({idx_code}) as usize;\n{pad}let {val_tmp} = {coerced_val};\n{pad}__po_set_grow(&mut {base}, {idx_tmp}, {val_tmp});\n"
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
                                    if self.is_local_var(n) {
                                        let target_ty = self.lookup_var(n).unwrap();
                                        let coerced = self.coerce(format!("{tmp}.{i}"), t, &target_ty)?;
                                        writeln!(&mut out, "{pad}{n} = {coerced};").unwrap();
                                    } else {
                                        let owned_t = t.to_owned_value_type();
                                        let coerced = self.coerce(format!("{tmp}.{i}"), t, &owned_t)?;
                                        self.define_var(n, owned_t.clone());
                                        writeln!(
                                            &mut out,
                                            "{pad}let mut {n}: {} = {coerced};",
                                            owned_t.to_rust_str()
                                        )
                                        .unwrap();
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
                let mut mutated = HashSet::new();
                collect_mutated_vars_stmts(body, &mut mutated);
                let (bind_name, iter_code, elem_ty) =
                    self.emit_for_header(var, &iter.node, Some(&mutated))?;
                let mut out = format!("{pad}for {bind_name} in {iter_code} {{\n");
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

    fn as_i64_expr(code: String, ty: &RustType) -> String {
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

    fn emit_for_header(
        &mut self,
        var: &Pattern,
        iter: &Expr,
        mutated_in_body: Option<&HashSet<String>>,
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

    /// Evaluate an expression in a read-only/borrowed context (avoids cloning `Ident` / `Index`).
    fn emit_expr_borrowed(
        &mut self,
        expr: &Expr,
        hint: Option<&RustType>,
    ) -> Result<(String, RustType), String> {
        match expr {
            Expr::Ident(name) => {
                let ty = self
                    .lookup_var(name)
                    .ok_or_else(|| format!("unknown identifier `{name}`"))?;
                Ok((name.clone(), ty))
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

    fn eval_static_i64_in_scope(&self, expr: &Expr) -> Option<i64> {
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

    fn emit_expr(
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
                if ty.is_copy() {
                    Ok((name.clone(), ty))
                } else {
                    Ok((format!("{name}.clone()"), ty))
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
            Expr::Slice { base, start, end } => {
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
                Ok((
                    format!("({bc})[{s_code}..{e_code}].to_vec()"),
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
                Ok((format!("{name}({})", arg_codes.join(", ")), sig.ret))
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

    fn emit_list_comp(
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
                                            "{{ let mut {arr_tmp} = [{zero}; {target_len}]; for {bind_name} in 0i64..{e}i64 {{ {arr_tmp}[({bind_name}) as usize] = {coerced_elem}; }} {arr_tmp} }}"
                                        )
                                    } else {
                                        let idx_tmp = self.next_tmp();
                                        format!(
                                            "{{ let mut {arr_tmp} = [{zero}; {target_len}]; let mut {idx_tmp}: usize = 0; for {bind_name} in {s}i64{op}{e}i64 {{ {arr_tmp}[{idx_tmp}] = {coerced_elem}; {idx_tmp} += 1; }} {arr_tmp} }}"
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
                                        format!("let {bind_name} = {src_tmp}[{idx_tmp}]; ")
                                    } else {
                                        format!("let {bind_name} = {src_tmp}[{idx_tmp}].clone(); ")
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
            self.push_scope();
            if bind_name != "_" {
                self.define_var(&bind_name, iter_elem_ty);
            }
            let (ec, et) = self.emit_expr(&elem.node, elem_hint)?;
            self.pop_scope();
            let final_elem_ty = elem_hint.cloned().unwrap_or_else(|| et.to_owned_value_type());
            let coerced_elem = self.coerce(ec, &et, &final_elem_ty)?;
            let code = format!(
                "({iter_code}).map(|{bind_name}| {coerced_elem}).collect::<Vec<{}>>()",
                final_elem_ty.to_rust_str()
            );
            return Ok((code, RustType::Vec(Box::new(final_elem_ty))));
        }

        // General path: Filtered Vec comprehension (borrowing iterable with zero input clone)
        let (bind_name, iter_code, iter_elem_ty) = self.emit_for_header(var, &iter.node, None)?;
        self.push_scope();
        if bind_name != "_" {
            self.define_var(&bind_name, iter_elem_ty);
        }
        let f = filter.unwrap();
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
            "{{ let mut {acc_tmp}: Vec<{}> = Vec::new(); for {bind_name} in {iter_code} {{ if {fc} {{ {acc_tmp}.push({coerced_elem}); }} }} {acc_tmp} }}",
            final_elem_ty.to_rust_str()
        );
        Ok((code, RustType::Vec(Box::new(final_elem_ty))))
    }

    fn emit_binary(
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
                    BinOp::Add => format!("(({l}).wrapping_add({r}))"),
                    BinOp::Sub => format!("(({l}).wrapping_sub({r}))"),
                    BinOp::Mul => format!("(({l}).wrapping_mul({r}))"),
                    BinOp::Div => format!("(({l}) / ({r}))"),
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

// =============================================================================
// Static Program Analysis (Read-Only Slices, Pure 8-Bit LUTs, Fixed Stack Arrays)
// =============================================================================

fn collect_mutated_vars_pattern(pat: &Pattern, out: &mut HashSet<String>) {
    match pat {
        Pattern::Ident(n) => {
            out.insert(n.clone());
        }
        Pattern::Index { base, .. } => {
            out.insert(base.clone());
        }
        Pattern::Tuple(ps) => {
            for p in ps {
                collect_mutated_vars_pattern(p, out);
            }
        }
        _ => {}
    }
}

fn collect_mutated_vars_stmts(stmts: &[Spanned<Stmt>], out: &mut HashSet<String>) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, .. } => collect_mutated_vars_pattern(pattern, out),
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                collect_mutated_vars_stmts(body, out);
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                collect_mutated_vars_stmts(then_branch, out);
                if let Some(eb) = else_branch {
                    collect_mutated_vars_stmts(eb, out);
                }
            }
            _ => {}
        }
    }
}

fn collect_called_fns_expr(expr: &Expr, out: &mut HashSet<String>) {
    match expr {
        Expr::Call { callee, args, .. } => {
            if let Expr::Ident(name) = &callee.node {
                out.insert(name.clone());
            }
            collect_called_fns_expr(&callee.node, out);
            for a in args {
                collect_called_fns_expr(&a.value.node, out);
            }
        }
        Expr::Unary { expr: e, .. } | Expr::Card(e) => collect_called_fns_expr(&e.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_called_fns_expr(&lhs.node, out);
            collect_called_fns_expr(&rhs.node, out);
        }
        Expr::Index { base, index } => {
            collect_called_fns_expr(&base.node, out);
            collect_called_fns_expr(&index.node, out);
        }
        Expr::Slice { base, start, end } => {
            collect_called_fns_expr(&base.node, out);
            if let Some(s) = start {
                collect_called_fns_expr(&s.node, out);
            }
            if let Some(e) = end {
                collect_called_fns_expr(&e.node, out);
            }
        }
        Expr::Range { start, end, .. } => {
            collect_called_fns_expr(&start.node, out);
            collect_called_fns_expr(&end.node, out);
        }
        Expr::List(xs) | Expr::Tuple(xs) => {
            for x in xs {
                collect_called_fns_expr(&x.node, out);
            }
        }
        Expr::ListComp {
            elem, iter, filter, ..
        } => {
            collect_called_fns_expr(&elem.node, out);
            collect_called_fns_expr(&iter.node, out);
            if let Some(f) = filter {
                collect_called_fns_expr(&f.node, out);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_called_fns_expr(&cond.node, out);
            collect_called_fns_expr(&then_expr.node, out);
            collect_called_fns_expr(&else_expr.node, out);
        }
        _ => {}
    }
}

fn collect_called_fns_stmts(stmts: &[Spanned<Stmt>], out: &mut HashSet<String>) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, value, .. } => {
                if let Pattern::Index { index, .. } = pattern {
                    collect_called_fns_expr(&index.node, out);
                }
                collect_called_fns_expr(&value.node, out);
            }
            Stmt::For { iter, body, .. } => {
                collect_called_fns_expr(&iter.node, out);
                collect_called_fns_stmts(body, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_called_fns_expr(&cond.node, out);
                collect_called_fns_stmts(body, out);
            }
            Stmt::Loop { body } => collect_called_fns_stmts(body, out),
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                collect_called_fns_expr(&cond.node, out);
                collect_called_fns_stmts(then_branch, out);
                if let Some(eb) = else_branch {
                    collect_called_fns_stmts(eb, out);
                }
            }
            Stmt::Return(Some(e)) | Stmt::Expr(e) | Stmt::Assert { cond: e, .. } => {
                collect_called_fns_expr(&e.node, out);
            }
            Stmt::Print(args) => {
                for a in args {
                    collect_called_fns_expr(&a.node, out);
                }
            }
            _ => {}
        }
    }
}

fn find_recursive_fns(fns: &[PreparedFn]) -> HashSet<String> {
    let mut graph: HashMap<String, HashSet<String>> = HashMap::new();
    for f in fns {
        let mut called = HashSet::new();
        collect_called_fns_stmts(&f.body, &mut called);
        graph.insert(f.name.clone(), called);
    }
    let mut recursive = HashSet::new();
    for f in fns {
        // BFS from f's callees to see if f is reachable again.
        let mut visited = HashSet::new();
        let mut stack: Vec<String> = graph
            .get(&f.name)
            .map(|s| s.iter().cloned().collect())
            .unwrap_or_default();
        while let Some(cur) = stack.pop() {
            if cur == f.name {
                recursive.insert(f.name.clone());
                break;
            }
            if visited.insert(cur.clone()) {
                if let Some(nexts) = graph.get(&cur) {
                    for n in nexts {
                        stack.push(n.clone());
                    }
                }
            }
        }
    }
    recursive
}

fn eval_const_i64(expr: &Expr, const_ints: &HashMap<String, i64>) -> Option<i64> {
    match expr {
        Expr::Int(n) => i64::try_from(*n).ok(),
        Expr::Ident(name) => const_ints.get(name).copied(),
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => eval_const_i64(&inner.node, const_ints)?.checked_neg(),
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_const_i64(&lhs.node, const_ints)?;
            let r = eval_const_i64(&rhs.node, const_ints)?;
            match op {
                BinOp::Add => l.checked_add(r),
                BinOp::Sub => l.checked_sub(r),
                BinOp::Mul => l.checked_mul(r),
                BinOp::BitAnd => Some(l & r),
                BinOp::BitOr => Some(l | r),
                BinOp::Xor => Some(l ^ r),
                _ => None,
            }
        }
        _ => None,
    }
}

fn is_literal_or_const_pure(expr: &Expr, const_ints: &HashMap<String, i64>) -> bool {
    match expr {
        Expr::Int(_) | Expr::Bool(_) => true,
        Expr::Ident(name) => const_ints.contains_key(name),
        Expr::Unary { expr: e, .. } => is_literal_or_const_pure(&e.node, const_ints),
        Expr::Binary { op, lhs, rhs } => {
            !matches!(op, BinOp::Div | BinOp::Mod)
                && is_literal_or_const_pure(&lhs.node, const_ints)
                && is_literal_or_const_pure(&rhs.node, const_ints)
        }
        _ => false,
    }
}

/// Checks whether all references to `param_name` inside `expr` are strictly 8-bit masked
/// (`p & C` with `0 <= C <= 255` or passed directly to a known byte-masked callee parameter).
fn expr_uses_param_byte_masked(
    expr: &Expr,
    param_name: &str,
    masked_params: &HashMap<String, Vec<bool>>,
) -> bool {
    match expr {
        Expr::Ident(n) => n != param_name,
        Expr::Binary {
            op: BinOp::BitAnd,
            lhs,
            rhs,
        } => {
            if matches!(&lhs.node, Expr::Ident(n) if n == param_name) {
                if let Expr::Int(c) = rhs.node {
                    if (0..=255).contains(&c) {
                        return true;
                    }
                }
            }
            if matches!(&rhs.node, Expr::Ident(n) if n == param_name) {
                if let Expr::Int(c) = lhs.node {
                    if (0..=255).contains(&c) {
                        return true;
                    }
                }
            }
            expr_uses_param_byte_masked(&lhs.node, param_name, masked_params)
                && expr_uses_param_byte_masked(&rhs.node, param_name, masked_params)
        }
        Expr::Call { callee, args, .. } => {
            let callee_mask = match &callee.node {
                Expr::Ident(cname) => masked_params.get(cname),
                _ => None,
            };
            args.iter().enumerate().all(|(idx, a)| {
                if matches!(&a.value.node, Expr::Ident(n) if n == param_name) {
                    callee_mask.and_then(|m| m.get(idx)).copied().unwrap_or(false)
                } else {
                    expr_uses_param_byte_masked(&a.value.node, param_name, masked_params)
                }
            })
        }
        Expr::Unary { expr: e, .. } | Expr::Card(e) => {
            expr_uses_param_byte_masked(&e.node, param_name, masked_params)
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_uses_param_byte_masked(&lhs.node, param_name, masked_params)
                && expr_uses_param_byte_masked(&rhs.node, param_name, masked_params)
        }
        Expr::Index { base, index } => {
            expr_uses_param_byte_masked(&base.node, param_name, masked_params)
                && expr_uses_param_byte_masked(&index.node, param_name, masked_params)
        }
        Expr::Slice { base, start, end } => {
            expr_uses_param_byte_masked(&base.node, param_name, masked_params)
                && start
                    .as_ref()
                    .is_none_or(|s| expr_uses_param_byte_masked(&s.node, param_name, masked_params))
                && end
                    .as_ref()
                    .is_none_or(|e| expr_uses_param_byte_masked(&e.node, param_name, masked_params))
        }
        Expr::Range { start, end, .. } => {
            expr_uses_param_byte_masked(&start.node, param_name, masked_params)
                && expr_uses_param_byte_masked(&end.node, param_name, masked_params)
        }
        Expr::List(xs) | Expr::Tuple(xs) => xs
            .iter()
            .all(|x| expr_uses_param_byte_masked(&x.node, param_name, masked_params)),
        Expr::ListComp {
            elem, iter, filter, ..
        } => {
            expr_uses_param_byte_masked(&elem.node, param_name, masked_params)
                && expr_uses_param_byte_masked(&iter.node, param_name, masked_params)
                && filter
                    .as_ref()
                    .is_none_or(|f| expr_uses_param_byte_masked(&f.node, param_name, masked_params))
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_uses_param_byte_masked(&cond.node, param_name, masked_params)
                && expr_uses_param_byte_masked(&then_expr.node, param_name, masked_params)
                && expr_uses_param_byte_masked(&else_expr.node, param_name, masked_params)
        }
        _ => true,
    }
}

fn stmts_use_param_byte_masked(
    stmts: &[Spanned<Stmt>],
    param_name: &str,
    masked_params: &HashMap<String, Vec<bool>>,
) -> bool {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, value, .. } => {
                if let Pattern::Index { index, .. } = pattern {
                    if !expr_uses_param_byte_masked(&index.node, param_name, masked_params) {
                        return false;
                    }
                }
                if !expr_uses_param_byte_masked(&value.node, param_name, masked_params) {
                    return false;
                }
            }
            Stmt::For { iter, body, .. } => {
                if !expr_uses_param_byte_masked(&iter.node, param_name, masked_params)
                    || !stmts_use_param_byte_masked(body, param_name, masked_params)
                {
                    return false;
                }
            }
            Stmt::While { cond, body, .. } => {
                if !expr_uses_param_byte_masked(&cond.node, param_name, masked_params)
                    || !stmts_use_param_byte_masked(body, param_name, masked_params)
                {
                    return false;
                }
            }
            Stmt::Loop { body } => {
                if !stmts_use_param_byte_masked(body, param_name, masked_params) {
                    return false;
                }
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                if !expr_uses_param_byte_masked(&cond.node, param_name, masked_params)
                    || !stmts_use_param_byte_masked(then_branch, param_name, masked_params)
                {
                    return false;
                }
                if let Some(eb) = else_branch {
                    if !stmts_use_param_byte_masked(eb, param_name, masked_params) {
                        return false;
                    }
                }
            }
            Stmt::Return(Some(e)) | Stmt::Expr(e) | Stmt::Assert { cond: e, .. } => {
                if !expr_uses_param_byte_masked(&e.node, param_name, masked_params) {
                    return false;
                }
            }
            Stmt::Print(args) => {
                if !args
                    .iter()
                    .all(|a| expr_uses_param_byte_masked(&a.node, param_name, masked_params))
                {
                    return false;
                }
            }
            _ => {}
        }
    }
    true
}

fn compute_byte_masked_params(fns: &[PreparedFn]) -> HashMap<String, Vec<bool>> {
    let mut masked: HashMap<String, Vec<bool>> = HashMap::new();
    let mut mutated_map: HashMap<String, HashSet<String>> = HashMap::new();
    for f in fns {
        let mut m = HashSet::new();
        collect_mutated_vars_stmts(&f.body, &mut m);
        mutated_map.insert(f.name.clone(), m);
        let init: Vec<bool> = f
            .declared_params
            .iter()
            .map(|ty| *ty == RustType::U8)
            .collect();
        masked.insert(f.name.clone(), init);
    }

    loop {
        let mut changed = false;
        for f in fns {
            let mut_vars = &mutated_map[&f.name];
            let cur = masked[&f.name].clone();
            let mut next = cur.clone();
            for (idx, (p, ty)) in f.params.iter().zip(f.declared_params.iter()).enumerate() {
                if next[idx] {
                    continue;
                }
                if *ty == RustType::I64
                    && !mut_vars.contains(&p.name)
                    && stmts_use_param_byte_masked(&f.body, &p.name, &masked)
                {
                    next[idx] = true;
                    changed = true;
                }
            }
            masked.insert(f.name.clone(), next);
        }
        if !changed {
            break;
        }
    }
    masked
}

fn has_loop_or_call_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Call { .. } => true,
        Expr::Unary { expr: e, .. } | Expr::Card(e) => has_loop_or_call_expr(&e.node),
        Expr::Binary { lhs, rhs, .. } => {
            has_loop_or_call_expr(&lhs.node) || has_loop_or_call_expr(&rhs.node)
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            has_loop_or_call_expr(&cond.node)
                || has_loop_or_call_expr(&then_expr.node)
                || has_loop_or_call_expr(&else_expr.node)
        }
        _ => false,
    }
}

fn has_loop_or_call_stmts(stmts: &[Spanned<Stmt>]) -> bool {
    for s in stmts {
        match &s.node {
            Stmt::For { .. } | Stmt::While { .. } | Stmt::Loop { .. } => return true,
            Stmt::Assign { value, .. } => {
                if has_loop_or_call_expr(&value.node) {
                    return true;
                }
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                if has_loop_or_call_expr(&cond.node)
                    || has_loop_or_call_stmts(then_branch)
                    || else_branch
                        .as_ref()
                        .is_some_and(|eb| has_loop_or_call_stmts(eb))
                {
                    return true;
                }
            }
            Stmt::Return(Some(e)) | Stmt::Expr(e) => {
                if has_loop_or_call_expr(&e.node) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn expr_is_pure_total(expr: &Expr, pure_fns: &HashSet<String>) -> bool {
    match expr {
        Expr::Int(_) | Expr::Bool(_) | Expr::Ident(_) => true,
        Expr::Unary { expr: e, .. } => expr_is_pure_total(&e.node, pure_fns),
        Expr::Binary { op, lhs, rhs } => {
            !matches!(op, BinOp::Div | BinOp::Mod | BinOp::Concat)
                && expr_is_pure_total(&lhs.node, pure_fns)
                && expr_is_pure_total(&rhs.node, pure_fns)
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_is_pure_total(&cond.node, pure_fns)
                && expr_is_pure_total(&then_expr.node, pure_fns)
                && expr_is_pure_total(&else_expr.node, pure_fns)
        }
        Expr::Call { callee, using, args } => {
            if !using.is_empty() {
                return false;
            }
            match &callee.node {
                Expr::Ident(name) => {
                    pure_fns.contains(name)
                        && args.iter().all(|a| {
                            a.name.is_none() && expr_is_pure_total(&a.value.node, pure_fns)
                        })
                }
                _ => false,
            }
        }
        _ => false,
    }
}

fn stmts_contain_continue(stmts: &[Spanned<Stmt>]) -> bool {
    for s in stmts {
        match &s.node {
            Stmt::Continue => return true,
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                if stmts_contain_continue(then_branch)
                    || else_branch
                        .as_ref()
                        .is_some_and(|eb| stmts_contain_continue(eb))
                {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

/// Verifies a `while` loop has a strictly decreasing positive counter bounded by `MAX_LUT_WHILE_BOUND`.
fn while_terminates_bounded(
    cond: &Expr,
    body: &[Spanned<Stmt>],
    known_const_locals: &HashMap<String, i64>,
) -> bool {
    let (var_name, is_gt_zero) = match cond {
        Expr::Binary {
            op: BinOp::Gt,
            lhs,
            rhs,
        } if matches!(rhs.node, Expr::Int(0)) => match &lhs.node {
            Expr::Ident(v) => (v.as_str(), true),
            _ => return false,
        },
        Expr::Binary {
            op: BinOp::Ne,
            lhs,
            rhs,
        } if matches!(rhs.node, Expr::Int(0)) => match &lhs.node {
            Expr::Ident(v) => (v.as_str(), false),
            _ => return false,
        },
        _ => return false,
    };

    let Some(&init_val) = known_const_locals.get(var_name) else {
        return false;
    };
    if init_val < 0 || init_val > MAX_LUT_WHILE_BOUND {
        return false;
    }
    if stmts_contain_continue(body) {
        return false;
    }

    // Require exactly one top-level assignment to `var_name` that strictly decreases it,
    // and no nested assignments to `var_name` inside branches/loops.
    let mut found_decrease = false;
    for s in body {
        match &s.node {
            Stmt::Assign {
                pattern: Pattern::Ident(n),
                value,
                ..
            } if n == var_name => {
                if found_decrease {
                    return false;
                }
                let ok_update = match &value.node {
                    Expr::Binary {
                        op: BinOp::Shr,
                        lhs,
                        rhs,
                    } if matches!(&lhs.node, Expr::Ident(v) if v == var_name) => {
                        matches!(rhs.node, Expr::Int(k) if (1..64).contains(&k))
                    }
                    Expr::Binary {
                        op: BinOp::Sub,
                        lhs,
                        rhs,
                    } if is_gt_zero && matches!(&lhs.node, Expr::Ident(v) if v == var_name) => {
                        matches!(rhs.node, Expr::Int(k) if k >= 1)
                    }
                    _ => false,
                };
                if !ok_update {
                    return false;
                }
                found_decrease = true;
            }
            other => {
                let mut nested_mut = HashSet::new();
                collect_mutated_vars_stmts(&[Spanned::new(other.clone(), s.span)], &mut nested_mut);
                if nested_mut.contains(var_name) {
                    return false;
                }
            }
        }
    }
    found_decrease
}

fn stmts_are_pure_total(
    stmts: &[Spanned<Stmt>],
    pure_fns: &HashSet<String>,
    const_ints: &HashMap<String, i64>,
    known_const_locals: &mut HashMap<String, i64>,
) -> bool {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, value, .. } => {
                if !expr_is_pure_total(&value.node, pure_fns) {
                    return false;
                }
                match pattern {
                    Pattern::Ident(n) => {
                        if let Some(c) = eval_const_i64(&value.node, const_ints) {
                            known_const_locals.insert(n.clone(), c);
                        } else {
                            known_const_locals.remove(n);
                        }
                    }
                    Pattern::Wildcard => {}
                    _ => return false,
                }
            }
            Stmt::For { var, iter, body } => {
                if !matches!(var, Pattern::Ident(_) | Pattern::Wildcard) {
                    return false;
                }
                let Expr::Range {
                    start,
                    end,
                    inclusive,
                } = &iter.node
                else {
                    return false;
                };
                let (Some(lo), Some(hi)) = (
                    eval_const_i64(&start.node, const_ints),
                    eval_const_i64(&end.node, const_ints),
                ) else {
                    return false;
                };
                let count = if *inclusive { hi - lo + 1 } else { hi - lo };
                if !(0..=MAX_LUT_LOOP_ITERS).contains(&count) {
                    return false;
                }
                let mut mutated = HashSet::new();
                collect_mutated_vars_stmts(body, &mut mutated);
                for m in &mutated {
                    known_const_locals.remove(m);
                }
                let mut inner_consts = known_const_locals.clone();
                if !stmts_are_pure_total(body, pure_fns, const_ints, &mut inner_consts) {
                    return false;
                }
            }
            Stmt::While { cond, body, .. } => {
                if !expr_is_pure_total(&cond.node, pure_fns) {
                    return false;
                }
                if !while_terminates_bounded(&cond.node, body, known_const_locals) {
                    return false;
                }
                let mut mutated = HashSet::new();
                collect_mutated_vars_stmts(body, &mut mutated);
                for m in &mutated {
                    known_const_locals.remove(m);
                }
                let mut inner_consts = known_const_locals.clone();
                if !stmts_are_pure_total(body, pure_fns, const_ints, &mut inner_consts) {
                    return false;
                }
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                if !expr_is_pure_total(&cond.node, pure_fns) {
                    return false;
                }
                let mut t_consts = known_const_locals.clone();
                if !stmts_are_pure_total(then_branch, pure_fns, const_ints, &mut t_consts) {
                    return false;
                }
                let mut mutated = HashSet::new();
                collect_mutated_vars_stmts(then_branch, &mut mutated);
                if let Some(eb) = else_branch {
                    let mut e_consts = known_const_locals.clone();
                    if !stmts_are_pure_total(eb, pure_fns, const_ints, &mut e_consts) {
                        return false;
                    }
                    collect_mutated_vars_stmts(eb, &mut mutated);
                }
                for m in &mutated {
                    known_const_locals.remove(m);
                }
            }
            Stmt::Return(Some(e)) | Stmt::Expr(e) => {
                if !expr_is_pure_total(&e.node, pure_fns) {
                    return false;
                }
            }
            Stmt::Return(None) | Stmt::Break(None) | Stmt::Continue => {}
            _ => return false,
        }
    }
    true
}

fn compute_pure_total_fns(
    fns: &[PreparedFn],
    recursive_fns: &HashSet<String>,
    const_ints: &HashMap<String, i64>,
) -> HashSet<String> {
    let mut pure_fns = HashSet::new();
    loop {
        let mut changed = false;
        for f in fns {
            if f.is_constant_time
                || recursive_fns.contains(&f.name)
                || pure_fns.contains(&f.name)
            {
                continue;
            }
            let mut known_consts = HashMap::new();
            if stmts_are_pure_total(&f.body, &pure_fns, const_ints, &mut known_consts) {
                pure_fns.insert(f.name.clone());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    pure_fns
}

fn compute_lut_fns(
    fns: &[PreparedFn],
    pure_total: &HashSet<String>,
    byte_masked: &HashMap<String, Vec<bool>>,
) -> HashSet<String> {
    let mut luts = HashSet::new();
    for f in fns {
        if f.is_constant_time {
            continue;
        }
        if f.params.len() != 1 {
            continue;
        }
        if !pure_total.contains(&f.name) {
            continue;
        }
        if !matches!(f.declared_ret, RustType::U8 | RustType::I64 | RustType::Bool) {
            continue;
        }
        let is_param_byte_domain = byte_masked
            .get(&f.name)
            .and_then(|v| v.first())
            .copied()
            .unwrap_or(false);
        if is_param_byte_domain && has_loop_or_call_stmts(&f.body) {
            luts.insert(f.name.clone());
        }
    }
    luts
}

// --- Fixed-size stack array & byte-buffer inference ---

fn eval_interval(
    expr: &Expr,
    intervals: &HashMap<String, (i64, i64)>,
    const_ints: &HashMap<String, i64>,
) -> Option<(i64, i64)> {
    match expr {
        Expr::Int(n) => {
            let v = i64::try_from(*n).ok()?;
            Some((v, v))
        }
        Expr::Ident(n) => {
            if let Some(&iv) = intervals.get(n) {
                Some(iv)
            } else {
                const_ints.get(n).map(|&c| (c, c))
            }
        }
        Expr::Binary { op, lhs, rhs } => {
            let (l0, l1) = eval_interval(&lhs.node, intervals, const_ints)?;
            let (r0, r1) = eval_interval(&rhs.node, intervals, const_ints)?;
            match op {
                BinOp::Add => Some((l0.checked_add(r0)?, l1.checked_add(r1)?)),
                BinOp::Sub => Some((l0.checked_sub(r1)?, l1.checked_sub(r0)?)),
                BinOp::Mul => {
                    let ps = [
                        l0.checked_mul(r0)?,
                        l0.checked_mul(r1)?,
                        l1.checked_mul(r0)?,
                        l1.checked_mul(r1)?,
                    ];
                    Some((*ps.iter().min()?, *ps.iter().max()?))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn expr_guaranteed_byte(expr: &Expr, var_types: &HashMap<String, RustType>, fn_sigs: &HashMap<String, FnSig>) -> bool {
    match expr {
        Expr::Int(n) => (0..=255).contains(n),
        Expr::Ident(n) => matches!(var_types.get(n), Some(RustType::U8)),
        Expr::Index { base, .. } => {
            if let Expr::Ident(b) = &base.node {
                matches!(var_types.get(b).and_then(RustType::seq_elem), Some(RustType::U8))
            } else {
                false
            }
        }
        Expr::Binary {
            op: BinOp::BitAnd,
            lhs,
            rhs,
        } => {
            matches!(rhs.node, Expr::Int(c) if (0..=255).contains(&c))
                || matches!(lhs.node, Expr::Int(c) if (0..=255).contains(&c))
        }
        Expr::Call { callee, .. } => {
            if let Expr::Ident(n) = &callee.node {
                matches!(fn_sigs.get(n).map(|s| &s.ret), Some(RustType::U8))
            } else {
                false
            }
        }
        _ => false,
    }
}

fn infer_expr_type(
    expr: &Expr,
    var_types: &HashMap<String, RustType>,
    const_types: &HashMap<String, RustType>,
    const_ints: &HashMap<String, i64>,
    fn_sigs: &HashMap<String, FnSig>,
    has_hex_import: bool,
    hint: Option<&RustType>,
) -> Option<RustType> {
    let lookup = |name: &str| var_types.get(name).or_else(|| const_types.get(name));
    let eval_bound = |e: &Expr| -> Option<i64> {
        match e {
            Expr::Card(inner) => {
                if let Expr::Ident(n) = &inner.node {
                    lookup(n)?.fixed_len().map(|k| k as i64)
                } else {
                    None
                }
            }
            Expr::Call { callee, using, args } if using.is_empty() && args.len() == 1 => {
                if let Expr::Ident(c) = &callee.node {
                    if c == "len" {
                        if let Expr::Ident(n) = &args[0].value.node {
                            return lookup(n)?.fixed_len().map(|k| k as i64);
                        }
                    }
                }
                None
            }
            other => eval_const_i64(other, const_ints),
        }
    };

    match expr {
        Expr::Int(n) => {
            if matches!(hint, Some(RustType::U8)) && (0..=255).contains(n) {
                Some(RustType::U8)
            } else {
                Some(RustType::I64)
            }
        }
        Expr::Bool(_) => Some(RustType::Bool),
        Expr::Str(_) => Some(RustType::Str),
        Expr::HexBytes(bytes) => {
            if RustType::fits_stack_array(&RustType::U8, bytes.len(), false) {
                Some(RustType::Array(Box::new(RustType::U8), bytes.len()))
            } else {
                Some(RustType::Vec(Box::new(RustType::U8)))
            }
        }
        Expr::Ident(n) => lookup(n).map(RustType::to_owned_value_type),
        Expr::Unary { op, .. } => match op {
            UnaryOp::Not => Some(RustType::Bool),
            UnaryOp::Neg | UnaryOp::BitNot | UnaryOp::Inv => Some(RustType::I64),
        },
        Expr::Binary { op, lhs, .. } => match op {
            BinOp::Eq
            | BinOp::Ne
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
            | BinOp::And
            | BinOp::Or => Some(RustType::Bool),
            BinOp::Concat => {
                let lt = infer_expr_type(
                    &lhs.node,
                    var_types,
                    const_types,
                    const_ints,
                    fn_sigs,
                    has_hex_import,
                    None,
                )?;
                Some(RustType::Vec(Box::new(lt.seq_elem()?.clone())))
            }
            _ => Some(RustType::I64),
        },
        Expr::Index { base, .. } => {
            let bt = infer_expr_type(
                &base.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                None,
            )?;
            bt.seq_elem().cloned()
        }
        Expr::Slice { base, .. } => {
            let bt = infer_expr_type(
                &base.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                None,
            )?;
            Some(RustType::Vec(Box::new(bt.seq_elem()?.clone())))
        }
        Expr::Card(_) => Some(RustType::I64),
        Expr::Tuple(items) => {
            let mut out = Vec::with_capacity(items.len());
            for (i, item) in items.iter().enumerate() {
                let h = match hint {
                    Some(RustType::Tuple(ts)) => ts.get(i),
                    _ => None,
                };
                out.push(infer_expr_type(
                    &item.node,
                    var_types,
                    const_types,
                    const_ints,
                    fn_sigs,
                    has_hex_import,
                    h,
                )?);
            }
            Some(RustType::Tuple(out))
        }
        Expr::List(items) => {
            let elem_hint = hint.and_then(RustType::seq_elem);
            if items.is_empty() {
                return elem_hint.map(|e| RustType::Vec(Box::new(e.clone())));
            }
            let first_ty = infer_expr_type(
                &items[0].node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                elem_hint,
            )?;
            let elem_ty = elem_hint.cloned().unwrap_or(first_ty);
            if RustType::fits_stack_array(&elem_ty, items.len(), false) {
                Some(RustType::Array(Box::new(elem_ty), items.len()))
            } else {
                Some(RustType::Vec(Box::new(elem_ty)))
            }
        }
        Expr::ListComp {
            elem,
            var,
            iter,
            filter,
        } => {
            let elem_hint = hint.and_then(RustType::seq_elem);
            let (iter_len, iter_elem_ty) = match &iter.node {
                Expr::Range {
                    start,
                    end,
                    inclusive,
                } => {
                    let len = match (eval_bound(&start.node), eval_bound(&end.node)) {
                        (Some(s), Some(e)) => {
                            let d = if *inclusive { e - s + 1 } else { e - s };
                            if d > 0 { Some(d as usize) } else { None }
                        }
                        _ => None,
                    };
                    (len, RustType::I64)
                }
                other => {
                    let it = infer_expr_type(
                        other,
                        var_types,
                        const_types,
                        const_ints,
                        fn_sigs,
                        has_hex_import,
                        None,
                    )?;
                    (it.fixed_len(), it.seq_elem()?.clone())
                }
            };
            let mut inner_vars = var_types.clone();
            if let Pattern::Ident(n) = var {
                inner_vars.insert(n.clone(), iter_elem_ty);
            }
            let inferred_elem = infer_expr_type(
                &elem.node,
                &inner_vars,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                elem_hint,
            )?;
            let elem_ty = elem_hint.cloned().unwrap_or(inferred_elem);
            if filter.is_none() {
                if let Some(n) = iter_len {
                    if RustType::fits_stack_array(&elem_ty, n, false) {
                        return Some(RustType::Array(Box::new(elem_ty), n));
                    }
                }
            }
            Some(RustType::Vec(Box::new(elem_ty)))
        }
        Expr::Call { callee, .. } => {
            let Expr::Ident(name) = &callee.node else {
                return None;
            };
            if name == "Hex" && has_hex_import {
                return Some(RustType::Vec(Box::new(RustType::U8)));
            }
            if name == "len" {
                return Some(RustType::I64);
            }
            fn_sigs.get(name).map(|s| s.ret.clone())
        }
        Expr::IfExpr {
            then_expr,
            else_expr,
            ..
        } => {
            let t1 = infer_expr_type(
                &then_expr.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                hint,
            )?;
            let t2 = infer_expr_type(
                &else_expr.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                hint,
            )?;
            if t1 == t2 { Some(t1) } else { hint.cloned() }
        }
        _ => None,
    }
}

#[derive(Default)]
struct VarUseStats {
    whole_assign_types: Vec<Option<RustType>>,
    has_explicit_ty: bool,
    has_index_assign: bool,
    index_bounds_ok: bool,
    max_index_hi: i64,
    min_index_lo: i64,
    all_writes_byte: bool,
    ever_read: bool,
    returned_directly: bool,
    init_all_byte_zeros_len: Option<usize>,
}

fn collect_reads_expr(expr: &Expr, reads: &mut HashSet<String>) {
    match expr {
        Expr::Ident(n) => {
            reads.insert(n.clone());
        }
        Expr::Unary { expr: e, .. } | Expr::Card(e) => collect_reads_expr(&e.node, reads),
        Expr::Binary { lhs, rhs, .. } => {
            collect_reads_expr(&lhs.node, reads);
            collect_reads_expr(&rhs.node, reads);
        }
        Expr::Index { base, index } => {
            collect_reads_expr(&base.node, reads);
            collect_reads_expr(&index.node, reads);
        }
        Expr::Slice { base, start, end } => {
            collect_reads_expr(&base.node, reads);
            if let Some(s) = start {
                collect_reads_expr(&s.node, reads);
            }
            if let Some(e) = end {
                collect_reads_expr(&e.node, reads);
            }
        }
        Expr::Range { start, end, .. } => {
            collect_reads_expr(&start.node, reads);
            collect_reads_expr(&end.node, reads);
        }
        Expr::List(xs) | Expr::Tuple(xs) => {
            for x in xs {
                collect_reads_expr(&x.node, reads);
            }
        }
        Expr::ListComp {
            elem, iter, filter, ..
        } => {
            collect_reads_expr(&elem.node, reads);
            collect_reads_expr(&iter.node, reads);
            if let Some(f) = filter {
                collect_reads_expr(&f.node, reads);
            }
        }
        Expr::Call { callee, args, .. } => {
            collect_reads_expr(&callee.node, reads);
            for a in args {
                collect_reads_expr(&a.value.node, reads);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_reads_expr(&cond.node, reads);
            collect_reads_expr(&then_expr.node, reads);
            collect_reads_expr(&else_expr.node, reads);
        }
        _ => {}
    }
}

fn is_const_byte_init_comp(expr: &Expr, const_ints: &HashMap<String, i64>) -> Option<usize> {
    if let Expr::ListComp {
        elem,
        iter,
        filter: None,
        ..
    } = expr
    {
        if matches!(elem.node, Expr::Int(c) if (0..=255).contains(&c)) {
            if let Expr::Range {
                start,
                end,
                inclusive,
            } = &iter.node
            {
                if let (Some(s), Some(e)) = (
                    eval_const_i64(&start.node, const_ints),
                    eval_const_i64(&end.node, const_ints),
                ) {
                    let len = if *inclusive { e - s + 1 } else { e - s };
                    if len > 0 {
                        return Some(len as usize);
                    }
                }
            }
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn scan_body_stats(
    stmts: &[Spanned<Stmt>],
    is_fn_top: bool,
    fn_ret_hint: Option<&RustType>,
    var_types: &mut HashMap<String, RustType>,
    intervals: &mut HashMap<String, (i64, i64)>,
    stats: &mut HashMap<String, VarUseStats>,
    return_types: &mut Vec<Option<RustType>>,
    call_sites: &mut HashMap<String, Vec<Vec<Option<RustType>>>>,
    const_types: &HashMap<String, RustType>,
    const_ints: &HashMap<String, i64>,
    fn_sigs: &HashMap<String, FnSig>,
    has_hex_import: bool,
) {
    let record_calls = |expr: &Expr,
                        vt: &HashMap<String, RustType>,
                        cs: &mut HashMap<String, Vec<Vec<Option<RustType>>>>| {
        collect_call_sites_expr(expr, vt, const_types, const_ints, fn_sigs, has_hex_import, cs);
    };

    let len = stmts.len();
    for (idx_stmt, s) in stmts.iter().enumerate() {
        let is_last = is_fn_top && idx_stmt + 1 == len;
        match &s.node {
            Stmt::Assign { pattern, ty, value } => {
                record_calls(&value.node, var_types, call_sites);
                let mut reads = HashSet::new();
                collect_reads_expr(&value.node, &mut reads);
                for r in reads {
                    if let Some(st) = stats.get_mut(&r) {
                        st.ever_read = true;
                    }
                }
                match pattern {
                    Pattern::Ident(name) => {
                        let existing_ty = var_types.get(name).cloned();
                        let rhs_ty = infer_expr_type(
                            &value.node,
                            var_types,
                            const_types,
                            const_ints,
                            fn_sigs,
                            has_hex_import,
                            existing_ty.as_ref(),
                        );
                        if let Some(iv) = eval_interval(&value.node, intervals, const_ints) {
                            intervals.insert(name.clone(), iv);
                        } else {
                            intervals.remove(name);
                        }
                        let st = stats.entry(name.clone()).or_insert_with(|| VarUseStats {
                            index_bounds_ok: true,
                            min_index_lo: i64::MAX,
                            max_index_hi: i64::MIN,
                            all_writes_byte: true,
                            ..Default::default()
                        });
                        if ty.is_some() {
                            st.has_explicit_ty = true;
                        }
                        if st.whole_assign_types.is_empty() {
                            st.init_all_byte_zeros_len =
                                is_const_byte_init_comp(&value.node, const_ints);
                        }
                        st.whole_assign_types.push(rhs_ty.clone());
                        if !var_types.contains_key(name) {
                            if let Some(rt) = rhs_ty {
                                var_types.insert(name.clone(), rt);
                            }
                        }
                    }
                    Pattern::Index { base, index } => {
                        record_calls(&index.node, var_types, call_sites);
                        let mut idx_reads = HashSet::new();
                        collect_reads_expr(&index.node, &mut idx_reads);
                        for r in idx_reads {
                            if let Some(st) = stats.get_mut(&r) {
                                st.ever_read = true;
                            }
                        }
                        let iv = eval_interval(&index.node, intervals, const_ints);
                        let val_is_byte = expr_guaranteed_byte(&value.node, var_types, fn_sigs);
                        let st = stats.entry(base.clone()).or_insert_with(|| VarUseStats {
                            index_bounds_ok: true,
                            min_index_lo: i64::MAX,
                            max_index_hi: i64::MIN,
                            all_writes_byte: true,
                            ..Default::default()
                        });
                        st.has_index_assign = true;
                        if !val_is_byte {
                            st.all_writes_byte = false;
                        }
                        if let Some((lo, hi)) = iv {
                            st.min_index_lo = st.min_index_lo.min(lo);
                            st.max_index_hi = st.max_index_hi.max(hi);
                        } else {
                            st.index_bounds_ok = false;
                        }
                    }
                    Pattern::Tuple(pats) => {
                        let rhs_ty = infer_expr_type(
                            &value.node,
                            var_types,
                            const_types,
                            const_ints,
                            fn_sigs,
                            has_hex_import,
                            None,
                        );
                        if let Some(RustType::Tuple(ts)) = rhs_ty {
                            for (p, t) in pats.iter().zip(ts.iter()) {
                                if let Pattern::Ident(n) = p {
                                    intervals.remove(n);
                                    var_types.entry(n.clone()).or_insert_with(|| t.clone());
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            Stmt::For { var, iter, body } => {
                record_calls(&iter.node, var_types, call_sites);
                let mut reads = HashSet::new();
                collect_reads_expr(&iter.node, &mut reads);
                for r in reads {
                    if let Some(st) = stats.get_mut(&r) {
                        st.ever_read = true;
                    }
                }
                let mut mutated = HashSet::new();
                collect_mutated_vars_stmts(body, &mut mutated);
                for m in &mutated {
                    intervals.remove(m);
                }
                let mut inner_intervals = intervals.clone();
                let mut inner_vars = var_types.clone();
                if let Pattern::Ident(n) = var {
                    if let Expr::Range {
                        start,
                        end,
                        inclusive,
                    } = &iter.node
                    {
                        inner_vars.insert(n.clone(), RustType::I64);
                        if let (Some(lo), Some(hi)) = (
                            eval_const_i64(&start.node, const_ints),
                            eval_const_i64(&end.node, const_ints),
                        ) {
                            let hi_inc = if *inclusive { hi } else { hi - 1 };
                            if lo <= hi_inc {
                                inner_intervals.insert(n.clone(), (lo, hi_inc));
                            }
                        }
                    } else if let Some(it) = infer_expr_type(
                        &iter.node,
                        var_types,
                        const_types,
                        const_ints,
                        fn_sigs,
                        has_hex_import,
                        None,
                    ) {
                        if let Some(el) = it.seq_elem() {
                            inner_vars.insert(n.clone(), el.clone());
                        }
                    }
                }
                scan_body_stats(
                    body,
                    false,
                    fn_ret_hint,
                    &mut inner_vars,
                    &mut inner_intervals,
                    stats,
                    return_types,
                    call_sites,
                    const_types,
                    const_ints,
                    fn_sigs,
                    has_hex_import,
                );
            }
            Stmt::While { cond, body, .. } => {
                record_calls(&cond.node, var_types, call_sites);
                let mut reads = HashSet::new();
                collect_reads_expr(&cond.node, &mut reads);
                for r in reads {
                    if let Some(st) = stats.get_mut(&r) {
                        st.ever_read = true;
                    }
                }
                let mut mutated = HashSet::new();
                collect_mutated_vars_stmts(body, &mut mutated);
                for m in &mutated {
                    intervals.remove(m);
                }
                let mut inner_intervals = intervals.clone();
                let mut inner_vars = var_types.clone();
                scan_body_stats(
                    body,
                    false,
                    fn_ret_hint,
                    &mut inner_vars,
                    &mut inner_intervals,
                    stats,
                    return_types,
                    call_sites,
                    const_types,
                    const_ints,
                    fn_sigs,
                    has_hex_import,
                );
            }
            Stmt::Loop { body } => {
                let mut mutated = HashSet::new();
                collect_mutated_vars_stmts(body, &mut mutated);
                for m in &mutated {
                    intervals.remove(m);
                }
                let mut inner_intervals = intervals.clone();
                let mut inner_vars = var_types.clone();
                scan_body_stats(
                    body,
                    false,
                    fn_ret_hint,
                    &mut inner_vars,
                    &mut inner_intervals,
                    stats,
                    return_types,
                    call_sites,
                    const_types,
                    const_ints,
                    fn_sigs,
                    has_hex_import,
                );
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                record_calls(&cond.node, var_types, call_sites);
                let mut reads = HashSet::new();
                collect_reads_expr(&cond.node, &mut reads);
                for r in reads {
                    if let Some(st) = stats.get_mut(&r) {
                        st.ever_read = true;
                    }
                }
                let mut t_iv = intervals.clone();
                let mut t_vt = var_types.clone();
                scan_body_stats(
                    then_branch,
                    false,
                    fn_ret_hint,
                    &mut t_vt,
                    &mut t_iv,
                    stats,
                    return_types,
                    call_sites,
                    const_types,
                    const_ints,
                    fn_sigs,
                    has_hex_import,
                );
                let mut mutated = HashSet::new();
                collect_mutated_vars_stmts(then_branch, &mut mutated);
                if let Some(eb) = else_branch {
                    let mut e_iv = intervals.clone();
                    let mut e_vt = var_types.clone();
                    scan_body_stats(
                        eb,
                        false,
                        fn_ret_hint,
                        &mut e_vt,
                        &mut e_iv,
                        stats,
                        return_types,
                        call_sites,
                        const_types,
                        const_ints,
                        fn_sigs,
                        has_hex_import,
                    );
                    collect_mutated_vars_stmts(eb, &mut mutated);
                }
                for m in &mutated {
                    intervals.remove(m);
                }
            }
            Stmt::Return(Some(e)) => {
                record_calls(&e.node, var_types, call_sites);
                if let Expr::Ident(n) = &e.node {
                    if let Some(st) = stats.get_mut(n) {
                        st.returned_directly = true;
                    }
                } else {
                    let mut reads = HashSet::new();
                    collect_reads_expr(&e.node, &mut reads);
                    for r in reads {
                        if let Some(st) = stats.get_mut(&r) {
                            st.ever_read = true;
                        }
                    }
                }
                let rt = infer_expr_type(
                    &e.node,
                    var_types,
                    const_types,
                    const_ints,
                    fn_sigs,
                    has_hex_import,
                    fn_ret_hint,
                );
                return_types.push(rt);
            }
            Stmt::Expr(e) => {
                record_calls(&e.node, var_types, call_sites);
                if is_last && fn_ret_hint.is_some_and(|r| *r != RustType::Unit) {
                    if let Expr::Ident(n) = &e.node {
                        if let Some(st) = stats.get_mut(n) {
                            st.returned_directly = true;
                        }
                    } else {
                        let mut reads = HashSet::new();
                        collect_reads_expr(&e.node, &mut reads);
                        for r in reads {
                            if let Some(st) = stats.get_mut(&r) {
                                st.ever_read = true;
                            }
                        }
                    }
                    let rt = infer_expr_type(
                        &e.node,
                        var_types,
                        const_types,
                        const_ints,
                        fn_sigs,
                        has_hex_import,
                        fn_ret_hint,
                    );
                    return_types.push(rt);
                } else {
                    let mut reads = HashSet::new();
                    collect_reads_expr(&e.node, &mut reads);
                    for r in reads {
                        if let Some(st) = stats.get_mut(&r) {
                            st.ever_read = true;
                        }
                    }
                }
            }
            Stmt::Assert { cond, .. } => {
                record_calls(&cond.node, var_types, call_sites);
                let mut reads = HashSet::new();
                collect_reads_expr(&cond.node, &mut reads);
                for r in reads {
                    if let Some(st) = stats.get_mut(&r) {
                        st.ever_read = true;
                    }
                }
            }
            Stmt::Print(args) => {
                for a in args {
                    record_calls(&a.node, var_types, call_sites);
                    let mut reads = HashSet::new();
                    collect_reads_expr(&a.node, &mut reads);
                    for r in reads {
                        if let Some(st) = stats.get_mut(&r) {
                            st.ever_read = true;
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

fn collect_call_sites_expr(
    expr: &Expr,
    var_types: &HashMap<String, RustType>,
    const_types: &HashMap<String, RustType>,
    const_ints: &HashMap<String, i64>,
    fn_sigs: &HashMap<String, FnSig>,
    has_hex_import: bool,
    call_sites: &mut HashMap<String, Vec<Vec<Option<RustType>>>>,
) {
    match expr {
        Expr::Call { callee, args, .. } => {
            for a in args {
                collect_call_sites_expr(
                    &a.value.node,
                    var_types,
                    const_types,
                    const_ints,
                    fn_sigs,
                    has_hex_import,
                    call_sites,
                );
            }
            if let Expr::Ident(cname) = &callee.node {
                if let Some(sig) = fn_sigs.get(cname) {
                    let arg_tys: Vec<Option<RustType>> = args
                        .iter()
                        .enumerate()
                        .map(|(i, a)| {
                            let h = sig.params.get(i).map(RustType::to_owned_value_type);
                            infer_expr_type(
                                &a.value.node,
                                var_types,
                                const_types,
                                const_ints,
                                fn_sigs,
                                has_hex_import,
                                h.as_ref(),
                            )
                        })
                        .collect();
                    call_sites.entry(cname.clone()).or_default().push(arg_tys);
                }
            }
        }
        Expr::Unary { expr: e, .. } | Expr::Card(e) => {
            collect_call_sites_expr(
                &e.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                call_sites,
            );
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_call_sites_expr(
                &lhs.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                call_sites,
            );
            collect_call_sites_expr(
                &rhs.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                call_sites,
            );
        }
        Expr::Index { base, index } => {
            collect_call_sites_expr(
                &base.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                call_sites,
            );
            collect_call_sites_expr(
                &index.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                call_sites,
            );
        }
        Expr::Slice { base, start, end } => {
            collect_call_sites_expr(
                &base.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                call_sites,
            );
            if let Some(s) = start {
                collect_call_sites_expr(
                    &s.node,
                    var_types,
                    const_types,
                    const_ints,
                    fn_sigs,
                    has_hex_import,
                    call_sites,
                );
            }
            if let Some(e) = end {
                collect_call_sites_expr(
                    &e.node,
                    var_types,
                    const_types,
                    const_ints,
                    fn_sigs,
                    has_hex_import,
                    call_sites,
                );
            }
        }
        Expr::Range { start, end, .. } => {
            collect_call_sites_expr(
                &start.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                call_sites,
            );
            collect_call_sites_expr(
                &end.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                call_sites,
            );
        }
        Expr::List(xs) | Expr::Tuple(xs) => {
            for x in xs {
                collect_call_sites_expr(
                    &x.node,
                    var_types,
                    const_types,
                    const_ints,
                    fn_sigs,
                    has_hex_import,
                    call_sites,
                );
            }
        }
        Expr::ListComp {
            elem, iter, filter, ..
        } => {
            collect_call_sites_expr(
                &elem.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                call_sites,
            );
            collect_call_sites_expr(
                &iter.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                call_sites,
            );
            if let Some(f) = filter {
                collect_call_sites_expr(
                    &f.node,
                    var_types,
                    const_types,
                    const_ints,
                    fn_sigs,
                    has_hex_import,
                    call_sites,
                );
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_call_sites_expr(
                &cond.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                call_sites,
            );
            collect_call_sites_expr(
                &then_expr.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                call_sites,
            );
            collect_call_sites_expr(
                &else_expr.node,
                var_types,
                const_types,
                const_ints,
                fn_sigs,
                has_hex_import,
                call_sites,
            );
        }
        _ => {}
    }
}

/// Checks if `promoted` has the same nesting depth and base scalar type as `declared`.
fn is_shape_refinement_of(promoted: &RustType, declared: &RustType) -> bool {
    match (promoted, declared) {
        (RustType::U8, RustType::U8)
        | (RustType::I64, RustType::I64)
        | (RustType::Bool, RustType::Bool)
        | (RustType::Str, RustType::Str)
        | (RustType::Unit, RustType::Unit) => true,
        (RustType::Array(pe, _), RustType::Vec(de))
        | (RustType::Vec(pe), RustType::Vec(de))
        | (RustType::Slice(pe), RustType::Vec(de))
        | (RustType::RefArray(pe, _), RustType::Vec(de)) => is_shape_refinement_of(pe, de),
        (RustType::Tuple(ps), RustType::Tuple(ds)) if ps.len() == ds.len() => {
            ps.iter().zip(ds.iter()).all(|(p, d)| is_shape_refinement_of(p, d))
        }
        _ => false,
    }
}

fn decide_local_types_from_stats(
    stats: &HashMap<String, VarUseStats>,
    fn_ret_elem_is_u8: bool,
) -> HashMap<String, RustType> {
    let mut locals = HashMap::new();
    for (name, st) in stats {
        if st.has_explicit_ty || st.whole_assign_types.is_empty() {
            continue;
        }
        // Special case: `[ 0 | _ in 0..N ]` byte buffer returned as `Byte[*]`
        if fn_ret_elem_is_u8
            && st.returned_directly
            && st.whole_assign_types.len() == 1
            && (!st.ever_read || st.all_writes_byte)
        {
            if let Some(n) = st.init_all_byte_zeros_len {
                let bounds_safe = !st.has_index_assign
                    || (st.index_bounds_ok
                        && st.min_index_lo >= 0
                        && st.max_index_hi < n as i64);
                if bounds_safe && RustType::fits_stack_array(&RustType::U8, n, false) {
                    locals.insert(name.clone(), RustType::Array(Box::new(RustType::U8), n));
                    continue;
                } else {
                    locals.insert(name.clone(), RustType::Vec(Box::new(RustType::U8)));
                    continue;
                }
            }
        }

        // Check if all whole-variable assignments agree on an exact `Array(elem, n)`
        let Some(first) = &st.whole_assign_types[0] else {
            continue;
        };
        if let RustType::Array(elem, n) = first {
            let all_same = st
                .whole_assign_types
                .iter()
                .all(|t| t.as_ref() == Some(first));
            if all_same {
                let bounds_safe = !st.has_index_assign
                    || (st.index_bounds_ok
                        && st.min_index_lo >= 0
                        && st.max_index_hi < *n as i64);
                if bounds_safe && RustType::fits_stack_array(elem, *n, false) {
                    locals.insert(name.clone(), first.clone());
                } else if matches!(elem.as_ref(), RustType::Array(inner, m) if RustType::fits_stack_array(inner, *m, true)) {
                    // Growing outer Vec with fixed-size stack inner arrays (e.g. `Vec<[u8; 4]>`)
                    locals.insert(name.clone(), RustType::Vec(elem.clone()));
                }
            }
        }
    }
    locals
}

fn analyze_program(
    fns: &[PreparedFn],
    main_stmts: &[Spanned<Stmt>],
    const_types: &HashMap<String, RustType>,
    const_ints: &HashMap<String, i64>,
    has_hex_import: bool,
) -> ProgramAnalysis {
    let recursive_fns = find_recursive_fns(fns);
    let byte_masked = compute_byte_masked_params(fns);
    let pure_total = compute_pure_total_fns(fns, &recursive_fns, const_ints);
    let lut_fns = compute_lut_fns(fns, &pure_total, &byte_masked);

    // Determine which array parameters are read-only (never mutated in function body).
    let mut readonly_params: HashMap<String, Vec<bool>> = HashMap::new();
    let mut fn_sigs: HashMap<String, FnSig> = HashMap::new();
    for f in fns {
        let mut mutated = HashSet::new();
        collect_mutated_vars_stmts(&f.body, &mut mutated);
        let ro: Vec<bool> = f
            .params
            .iter()
            .zip(f.declared_params.iter())
            .map(|(p, ty)| matches!(ty, RustType::Vec(_)) && !mutated.contains(&p.name))
            .collect();
        let init_params: Vec<RustType> = f
            .declared_params
            .iter()
            .zip(ro.iter())
            .map(|(ty, &is_ro)| {
                if is_ro {
                    if let RustType::Vec(inner) = ty {
                        return RustType::Slice(inner.clone());
                    }
                }
                ty.clone()
            })
            .collect();
        readonly_params.insert(f.name.clone(), ro);
        fn_sigs.insert(
            f.name.clone(),
            FnSig {
                params: init_params,
                ret: f.declared_ret.clone(),
            },
        );
    }

    let mut local_types: HashMap<String, HashMap<String, RustType>> = HashMap::new();

    // Fixed-point shape inference (converges in 2-4 iterations).
    for _iter in 0..8 {
        let mut changed = false;
        let mut all_call_sites: HashMap<String, Vec<Vec<Option<RustType>>>> = HashMap::new();
        let mut next_ret_types: HashMap<String, RustType> = HashMap::new();

        for f in fns {
            let sig = fn_sigs[&f.name].clone();
            let mut var_types: HashMap<String, RustType> = HashMap::new();
            for (p, ty) in f.params.iter().zip(sig.params.iter()) {
                var_types.insert(p.name.clone(), ty.clone());
            }
            if let Some(prev_locals) = local_types.get(&f.name) {
                for (k, v) in prev_locals {
                    var_types.insert(k.clone(), v.clone());
                }
            }
            let mut intervals = HashMap::new();
            let mut stats = HashMap::new();
            let mut ret_expr_types = Vec::new();
            let ret_hint = if f.declared_ret != RustType::Unit {
                Some(&f.declared_ret)
            } else {
                None
            };
            scan_body_stats(
                &f.body,
                true,
                ret_hint,
                &mut var_types,
                &mut intervals,
                &mut stats,
                &mut ret_expr_types,
                &mut all_call_sites,
                const_types,
                const_ints,
                &fn_sigs,
                has_hex_import,
            );

            let ret_elem_is_u8 = matches!(&f.declared_ret, RustType::Vec(e) if **e == RustType::U8);
            let new_locals = decide_local_types_from_stats(&stats, ret_elem_is_u8);
            if local_types.get(&f.name) != Some(&new_locals) {
                local_types.insert(f.name.clone(), new_locals);
                changed = true;
            }

            // Promote function return type to `Array` if every return expression agrees on the same `Array`
            if matches!(f.declared_ret, RustType::Vec(_)) && !ret_expr_types.is_empty() {
                if let Some(Some(first_rt @ RustType::Array(el, n))) = ret_expr_types.first() {
                    if ret_expr_types
                        .iter()
                        .all(|t| t.as_ref() == Some(first_rt))
                        && RustType::fits_stack_array(el, *n, false)
                        && is_shape_refinement_of(first_rt, &f.declared_ret)
                    {
                        next_ret_types.insert(f.name.clone(), first_rt.clone());
                    }
                }
            }
        }

        // Scan `main` statements
        {
            let mut var_types = local_types.get("__main__").cloned().unwrap_or_default();
            let mut intervals = HashMap::new();
            let mut stats = HashMap::new();
            let mut unused_rets = Vec::new();
            scan_body_stats(
                main_stmts,
                false,
                None,
                &mut var_types,
                &mut intervals,
                &mut stats,
                &mut unused_rets,
                &mut all_call_sites,
                const_types,
                const_ints,
                &fn_sigs,
                has_hex_import,
            );
            let new_main_locals = decide_local_types_from_stats(&stats, false);
            if local_types.get("__main__") != Some(&new_main_locals) {
                local_types.insert("__main__".to_string(), new_main_locals);
                changed = true;
            }
        }

        // Update return types
        for (fname, new_rt) in next_ret_types {
            if let Some(sig) = fn_sigs.get_mut(&fname) {
                if sig.ret != new_rt {
                    sig.ret = new_rt;
                    changed = true;
                }
            }
        }

        // Specialize read-only slice params to `&[Elem; N]` when ALL call sites agree on exact `Array(Elem, N)`
        for f in fns {
            let Some(sites) = all_call_sites.get(&f.name) else {
                continue;
            };
            if sites.is_empty() {
                continue;
            }
            let ro = &readonly_params[&f.name];
            let sig = fn_sigs.get_mut(&f.name).unwrap();
            for (p_idx, &is_ro) in ro.iter().enumerate() {
                if !is_ro {
                    continue;
                }
                let first_arg = sites[0].get(p_idx).and_then(|o| o.as_ref());
                let candidate = match first_arg {
                    Some(RustType::Array(el, n)) | Some(RustType::RefArray(el, n)) => {
                        let expected_ref = RustType::RefArray(el.clone(), *n);
                        let all_match = sites.iter().all(|s| {
                            matches!(
                                s.get(p_idx).and_then(|o| o.as_ref()),
                                Some(RustType::Array(e2, n2)) | Some(RustType::RefArray(e2, n2))
                                    if e2 == el && n2 == n
                            )
                        });
                        if all_match
                            && RustType::fits_stack_array(el, *n, false)
                            && is_shape_refinement_of(&expected_ref, &f.declared_params[p_idx])
                        {
                            Some(expected_ref)
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                if let Some(new_pty) = candidate {
                    if sig.params[p_idx] != new_pty {
                        sig.params[p_idx] = new_pty;
                        changed = true;
                    }
                }
            }
        }

        if !changed {
            break;
        }
    }

    ProgramAnalysis {
        fn_sigs,
        local_types,
        lut_fns,
        recursive_fns,
        const_ints: const_ints.clone(),
    }
}

// =============================================================================
// Pre-Codegen Algebraic Simplifier
// =============================================================================

const MAX_SIMPLIFY_DEPTH: usize = 64;

/// Returns `true` iff `expr` is syntactically pure and non-trapping (contains no
/// function calls, random sampling, lambdas, comprehensions, array indexing/slicing,
/// or division/modulo that could panic/trap or have side effects).
fn is_pure_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_)
        | Expr::Ident(_) => true,
        Expr::Unary { expr, .. } | Expr::Card(expr) => is_pure_expr(&expr.node),
        Expr::Binary { op, lhs, rhs } => {
            if matches!(op, BinOp::Div | BinOp::Mod) {
                return false;
            }
            is_pure_expr(&lhs.node) && is_pure_expr(&rhs.node)
        }
        Expr::Range {
            start: lhs,
            end: rhs,
            ..
        } => is_pure_expr(&lhs.node) && is_pure_expr(&rhs.node),
        Expr::Field { base, .. } => is_pure_expr(&base.node),
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            xs.iter().all(|x| is_pure_expr(&x.node))
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            is_pure_expr(&cond.node)
                && is_pure_expr(&then_expr.node)
                && is_pure_expr(&else_expr.node)
        }
        Expr::Index { .. }
        | Expr::Slice { .. }
        | Expr::Call { .. }
        | Expr::InlineSample(_)
        | Expr::Lambda { .. }
        | Expr::ListComp { .. }
        | Expr::SetComp { .. }
        | Expr::Map(_)
        | Expr::Prob(_)
        | Expr::Realizes { .. }
        | Expr::Indiff { .. } => false,
    }
}

/// Structural equality on pure AST expressions, ignoring source `Span`s.
fn expr_structurally_eq(a: &Expr, b: &Expr) -> bool {
    match (a, b) {
        (Expr::Int(x), Expr::Int(y)) => x == y,
        (Expr::Bool(x), Expr::Bool(y)) => x == y,
        (Expr::Str(x), Expr::Str(y)) => x == y,
        (Expr::HexBytes(x), Expr::HexBytes(y)) => x == y,
        (Expr::Ident(x), Expr::Ident(y)) => x == y,
        (
            Expr::Unary { op: op1, expr: e1 },
            Expr::Unary { op: op2, expr: e2 },
        ) => op1 == op2 && expr_structurally_eq(&e1.node, &e2.node),
        (
            Expr::Binary {
                op: op1,
                lhs: l1,
                rhs: r1,
            },
            Expr::Binary {
                op: op2,
                lhs: l2,
                rhs: r2,
            },
        ) => {
            op1 == op2
                && expr_structurally_eq(&l1.node, &l2.node)
                && expr_structurally_eq(&r1.node, &r2.node)
        }
        (
            Expr::Field {
                base: b1,
                field: f1,
            },
            Expr::Field {
                base: b2,
                field: f2,
            },
        ) => f1 == f2 && expr_structurally_eq(&b1.node, &b2.node),
        (
            Expr::Index {
                base: b1,
                index: i1,
            },
            Expr::Index {
                base: b2,
                index: i2,
            },
        ) => expr_structurally_eq(&b1.node, &b2.node) && expr_structurally_eq(&i1.node, &i2.node),
        (Expr::Card(x), Expr::Card(y)) => expr_structurally_eq(&x.node, &y.node),
        (Expr::Tuple(xs), Expr::Tuple(ys)) | (Expr::List(xs), Expr::List(ys)) => {
            xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys.iter())
                    .all(|(x, y)| expr_structurally_eq(&x.node, &y.node))
        }
        _ => false,
    }
}

/// Pure, bounded algebraic pre-codegen expression simplifier (`depth <= 64`).
///
/// Performs checked constant folding on integer/boolean literals and applies
/// verified algebraic identities only on pure (call-free, sample-free) operands.
fn simplify_expr(expr: &Spanned<Expr>, depth: usize) -> Spanned<Expr> {
    if depth > MAX_SIMPLIFY_DEPTH {
        return expr.clone();
    }
    let span = expr.span;
    let next = depth + 1;
    match &expr.node {
        Expr::Unary { op, expr: inner } => {
            let s_inner = simplify_expr(inner, next);
            match (op, &s_inner.node) {
                (UnaryOp::Not, Expr::Bool(b)) => return Spanned::new(Expr::Bool(!*b), span),
                (UnaryOp::Not, Expr::Unary { op: UnaryOp::Not, expr: x })
                    if is_pure_expr(&x.node) =>
                {
                    return Spanned::new(x.node.clone(), span);
                }
                (UnaryOp::Neg, Expr::Int(n)) => {
                    if let Some(v) = i64::try_from(*n).ok().and_then(i64::checked_neg) {
                        return Spanned::new(Expr::Int(i128::from(v)), span);
                    }
                }
                (UnaryOp::BitNot, Expr::Int(n)) => {
                    if let Ok(v) = i64::try_from(*n) {
                        return Spanned::new(Expr::Int(i128::from(!v)), span);
                    }
                }
                _ => {}
            }
            Spanned::new(
                Expr::Unary {
                    op: *op,
                    expr: Box::new(s_inner),
                },
                span,
            )
        }
        Expr::Binary { op, lhs, rhs } => {
            let sl = simplify_expr(lhs, next);
            let sr = simplify_expr(rhs, next);

            // Constant folding on integer literals (checked i64 arithmetic so overflow never panics).
            if let (Expr::Int(a_raw), Expr::Int(b_raw)) = (&sl.node, &sr.node) {
                if let (Ok(a), Ok(b)) = (i64::try_from(*a_raw), i64::try_from(*b_raw)) {
                    let folded: Option<Expr> = match op {
                        BinOp::Add => a.checked_add(b).map(|v| Expr::Int(i128::from(v))),
                        BinOp::Sub => a.checked_sub(b).map(|v| Expr::Int(i128::from(v))),
                        BinOp::Mul => a.checked_mul(b).map(|v| Expr::Int(i128::from(v))),
                        BinOp::Xor => Some(Expr::Int(i128::from(a ^ b))),
                        BinOp::BitAnd => Some(Expr::Int(i128::from(a & b))),
                        BinOp::BitOr => Some(Expr::Int(i128::from(a | b))),
                        BinOp::Shl => {
                            if (0..64).contains(&b) {
                                a.checked_shl(b as u32).map(|v| Expr::Int(i128::from(v)))
                            } else {
                                None
                            }
                        }
                        BinOp::Shr => {
                            if (0..64).contains(&b) {
                                a.checked_shr(b as u32).map(|v| Expr::Int(i128::from(v)))
                            } else {
                                None
                            }
                        }
                        BinOp::Eq => Some(Expr::Bool(a == b)),
                        BinOp::Ne => Some(Expr::Bool(a != b)),
                        _ => None,
                    };
                    if let Some(node) = folded {
                        return Spanned::new(node, span);
                    }
                }
            }

            // Constant folding on boolean literals.
            if let (Expr::Bool(a), Expr::Bool(b)) = (&sl.node, &sr.node) {
                let folded: Option<Expr> = match op {
                    BinOp::Eq => Some(Expr::Bool(a == b)),
                    BinOp::Ne => Some(Expr::Bool(a != b)),
                    BinOp::And => Some(Expr::Bool(*a && *b)),
                    BinOp::Or => Some(Expr::Bool(*a || *b)),
                    _ => None,
                };
                if let Some(node) = folded {
                    return Spanned::new(node, span);
                }
            }

            // Verified algebraic identities (ONLY on pure, call-free / sample-free expressions).
            if is_pure_expr(&sl.node) && is_pure_expr(&sr.node) {
                match op {
                    BinOp::Xor => {
                        if matches!(sr.node, Expr::Int(0)) {
                            return Spanned::new(sl.node, span);
                        }
                        if matches!(sl.node, Expr::Int(0)) {
                            return Spanned::new(sr.node, span);
                        }
                        if expr_structurally_eq(&sl.node, &sr.node) {
                            return Spanned::new(Expr::Int(0), span);
                        }
                    }
                    BinOp::Add => {
                        if matches!(sr.node, Expr::Int(0)) {
                            return Spanned::new(sl.node, span);
                        }
                        if matches!(sl.node, Expr::Int(0)) {
                            return Spanned::new(sr.node, span);
                        }
                    }
                    BinOp::Sub => {
                        if matches!(sr.node, Expr::Int(0)) {
                            return Spanned::new(sl.node, span);
                        }
                        if expr_structurally_eq(&sl.node, &sr.node) {
                            return Spanned::new(Expr::Int(0), span);
                        }
                    }
                    BinOp::Mul => {
                        if matches!(sr.node, Expr::Int(1)) {
                            return Spanned::new(sl.node, span);
                        }
                        if matches!(sl.node, Expr::Int(1)) {
                            return Spanned::new(sr.node, span);
                        }
                        if matches!(sr.node, Expr::Int(0)) || matches!(sl.node, Expr::Int(0)) {
                            return Spanned::new(Expr::Int(0), span);
                        }
                    }
                    BinOp::BitAnd => {
                        if matches!(sr.node, Expr::Int(0)) || matches!(sl.node, Expr::Int(0)) {
                            return Spanned::new(Expr::Int(0), span);
                        }
                        if let Expr::Binary {
                            op: BinOp::BitAnd,
                            rhs: m1,
                            ..
                        } = &sl.node
                        {
                            if expr_structurally_eq(&m1.node, &sr.node) {
                                return Spanned::new(sl.node, span);
                            }
                        }
                    }
                    BinOp::BitOr => {
                        if matches!(sr.node, Expr::Int(0)) {
                            return Spanned::new(sl.node, span);
                        }
                        if matches!(sl.node, Expr::Int(0)) {
                            return Spanned::new(sr.node, span);
                        }
                        if let Expr::Binary {
                            op: BinOp::BitOr,
                            rhs: m1,
                            ..
                        } = &sl.node
                        {
                            if expr_structurally_eq(&m1.node, &sr.node) {
                                return Spanned::new(sl.node, span);
                            }
                        }
                    }
                    BinOp::Shl | BinOp::Shr => {
                        if matches!(sr.node, Expr::Int(0)) {
                            return Spanned::new(sl.node, span);
                        }
                    }
                    _ => {}
                }
            }

            Spanned::new(
                Expr::Binary {
                    op: *op,
                    lhs: Box::new(sl),
                    rhs: Box::new(sr),
                },
                span,
            )
        }
        Expr::Call {
            callee,
            using,
            args,
        } => Spanned::new(
            Expr::Call {
                callee: Box::new(simplify_expr(callee, next)),
                using: using
                    .iter()
                    .map(|(k, v)| (k.clone(), simplify_expr(v, next)))
                    .collect(),
                args: args
                    .iter()
                    .map(|a| proofoven_syntax::CallArg {
                        name: a.name.clone(),
                        value: simplify_expr(&a.value, next),
                    })
                    .collect(),
            },
            span,
        ),
        Expr::Field { base, field } => Spanned::new(
            Expr::Field {
                base: Box::new(simplify_expr(base, next)),
                field: field.clone(),
            },
            span,
        ),
        Expr::Index { base, index } => Spanned::new(
            Expr::Index {
                base: Box::new(simplify_expr(base, next)),
                index: Box::new(simplify_expr(index, next)),
            },
            span,
        ),
        Expr::Slice { base, start, end } => Spanned::new(
            Expr::Slice {
                base: Box::new(simplify_expr(base, next)),
                start: start.as_ref().map(|s| Box::new(simplify_expr(s, next))),
                end: end.as_ref().map(|e| Box::new(simplify_expr(e, next))),
            },
            span,
        ),
        Expr::Range {
            start,
            end,
            inclusive,
        } => Spanned::new(
            Expr::Range {
                start: Box::new(simplify_expr(start, next)),
                end: Box::new(simplify_expr(end, next)),
                inclusive: *inclusive,
            },
            span,
        ),
        Expr::Tuple(items) => Spanned::new(
            Expr::Tuple(items.iter().map(|i| simplify_expr(i, next)).collect()),
            span,
        ),
        Expr::List(items) => Spanned::new(
            Expr::List(items.iter().map(|i| simplify_expr(i, next)).collect()),
            span,
        ),
        Expr::ListComp {
            elem,
            var,
            iter,
            filter,
        } => Spanned::new(
            Expr::ListComp {
                elem: Box::new(simplify_expr(elem, next)),
                var: var.clone(),
                iter: Box::new(simplify_expr(iter, next)),
                filter: filter.as_ref().map(|f| Box::new(simplify_expr(f, next))),
            },
            span,
        ),
        Expr::Card(inner) => Spanned::new(Expr::Card(Box::new(simplify_expr(inner, next))), span),
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => Spanned::new(
            Expr::IfExpr {
                cond: Box::new(simplify_expr(cond, next)),
                then_expr: Box::new(simplify_expr(then_expr, next)),
                else_expr: Box::new(simplify_expr(else_expr, next)),
            },
            span,
        ),
        _ => expr.clone(),
    }
}

fn simplify_pattern(pattern: &Pattern) -> Pattern {
    match pattern {
        Pattern::Index { base, index } => Pattern::Index {
            base: base.clone(),
            index: Box::new(simplify_expr(index, 0)),
        },
        Pattern::Tuple(pats) => Pattern::Tuple(pats.iter().map(simplify_pattern).collect()),
        other => other.clone(),
    }
}

fn simplify_stmt(stmt: &Spanned<Stmt>) -> Spanned<Stmt> {
    let span = stmt.span;
    let node = match &stmt.node {
        Stmt::Assign { pattern, ty, value } => Stmt::Assign {
            pattern: simplify_pattern(pattern),
            ty: ty.clone(),
            value: simplify_expr(value, 0),
        },
        Stmt::For { var, iter, body } => Stmt::For {
            var: simplify_pattern(var),
            iter: simplify_expr(iter, 0),
            body: simplify_stmts(body),
        },
        Stmt::While {
            cond,
            expected_iters,
            body,
        } => Stmt::While {
            cond: simplify_expr(cond, 0),
            expected_iters: expected_iters.as_ref().map(|e| simplify_expr(e, 0)),
            body: simplify_stmts(body),
        },
        Stmt::Loop { body } => Stmt::Loop {
            body: simplify_stmts(body),
        },
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => Stmt::If {
            cond: simplify_expr(cond, 0),
            then_branch: simplify_stmts(then_branch),
            else_branch: else_branch.as_ref().map(|b| simplify_stmts(b)),
        },
        Stmt::Return(expr_opt) => Stmt::Return(expr_opt.as_ref().map(|e| simplify_expr(e, 0))),
        Stmt::Assert { cond, msg } => Stmt::Assert {
            cond: simplify_expr(cond, 0),
            msg: msg.clone(),
        },
        Stmt::Print(args) => Stmt::Print(args.iter().map(|a| simplify_expr(a, 0)).collect()),
        Stmt::Expr(expr) => Stmt::Expr(simplify_expr(expr, 0)),
        other => other.clone(),
    };
    Spanned::new(node, span)
}

fn simplify_stmts(stmts: &[Spanned<Stmt>]) -> Vec<Spanned<Stmt>> {
    stmts.iter().map(simplify_stmt).collect()
}

fn has_constant_time_attr(attrs: &[proofoven_syntax::Attr]) -> bool {
    attrs.iter().any(|a| {
        a.name == "constant_time"
            || a.args.iter().any(|arg| {
                arg.name.as_deref() == Some("constant_time")
                    || matches!(&arg.value.node, Expr::Ident(id) if id == "constant_time")
            })
    })
}

/// Attempt to transpile a pure typed ProofOven AST into standalone safe Rust.
///
/// The emitted source begins with `#![forbid(unsafe_code)]`, has zero external
/// crate dependencies, and compiles cleanly via `rustc --edition=2021 -C opt-level=3`.
pub fn try_transpile_to_safe_rust(ast: &SourceFile, source_name: &str) -> Result<String, String> {
    let mut cg = Codegen::new();
    let mut prepared_fns: Vec<PreparedFn> = Vec::new();
    let mut simplified_consts: Vec<(String, Option<TypeExpr>, Spanned<Expr>)> = Vec::new();
    let mut simplified_main_stmts: Vec<Spanned<Stmt>> = Vec::new();

    // Pass 1: validate top-level declarations, simplify AST, and collect function signatures.
    for item in &ast.items {
        match &item.node {
            TopDecl::Level(_) => {}
            TopDecl::Import(imports) => {
                for imp in imports {
                    if Codegen::check_import(imp)? {
                        cg.has_hex_import = true;
                    }
                }
            }
            TopDecl::Const { name, ty, value } => {
                simplified_consts.push((name.clone(), ty.clone(), simplify_expr(value, 0)));
            }
            TopDecl::Fn {
                attrs,
                name,
                params,
                ret,
                body,
                ..
            } => {
                let is_ct = has_constant_time_attr(attrs);
                if is_ct {
                    return Err(format!(
                        "function `{name}` is annotated @constant_time; refusing unverified rustc lowering — falling back to constant-time-aware VM"
                    ));
                }
                let mut param_tys = Vec::with_capacity(params.len());
                for p in params {
                    let ty_expr = p
                        .ty
                        .as_ref()
                        .ok_or_else(|| format!("untyped parameter `{}` in fn `{name}`", p.name))?;
                    param_tys.push(Codegen::lower_type(ty_expr)?);
                }
                let ret_ty = match ret {
                    Some(t) => Codegen::lower_type(t)?,
                    None => RustType::Unit,
                };
                prepared_fns.push(PreparedFn {
                    name: name.clone(),
                    params: params.clone(),
                    declared_params: param_tys,
                    declared_ret: ret_ty,
                    body: simplify_stmts(body),
                    is_constant_time: is_ct,
                });
            }
            TopDecl::Stmt(stmt) => {
                simplified_main_stmts.push(simplify_stmt(&Spanned::new(stmt.clone(), item.span)));
            }
            other => {
                let kind = match other {
                    TopDecl::Protocol { .. } => "protocol",
                    TopDecl::Functionality { .. } => "functionality",
                    TopDecl::Oracle { .. } => "oracle",
                    TopDecl::Game { .. } => "game",
                    TopDecl::ZkTx { .. } => "zk_tx",
                    TopDecl::Theorem { .. } => "theorem",
                    TopDecl::Lemma { .. } => "lemma",
                    TopDecl::Scenario { .. } => "scenario",
                    TopDecl::Simulator { .. } => "simulator",
                    TopDecl::Algebra { .. } => "algebra",
                    TopDecl::Scheme { .. } => "scheme",
                    TopDecl::Impl { .. } => "impl",
                    TopDecl::Stub { .. } => "stub",
                    TopDecl::Assumption { .. } => "assumption",
                    _ => "non-native top-level declaration",
                };
                return Err(format!("unsupported construct `{kind}` for native Rust backend"));
            }
        }
    }

    let mut out = String::new();
    writeln!(&mut out, "#![forbid(unsafe_code)]").unwrap();
    writeln!(
        &mut out,
        "#![allow(unused_variables, dead_code, unused_mut, unused_parens, non_snake_case, unreachable_code)]"
    )
    .unwrap();
    writeln!(
        &mut out,
        "// Generated by ProofOven Stage B safe native Rust transpiler from {source_name}\n"
    )
    .unwrap();

    if cg.has_hex_import {
        out.push_str(
            r#"#[inline(always)]
fn __po_hex(s: &str) -> Vec<u8> {
    let clean: Vec<u8> = s.bytes().filter(|b| !b.is_ascii_whitespace() && *b != b'_').collect();
    assert!(clean.len() % 2 == 0, "Hex() string must have even length");
    let val = |b: u8| -> u8 {
        match b {
            b'0'..=b'9' => b - b'0',
            b'a'..=b'f' => b - b'a' + 10,
            b'A'..=b'F' => b - b'A' + 10,
            _ => panic!("invalid hex digit"),
        }
    };
    clean.chunks_exact(2).map(|c| (val(c[0]) << 4) | val(c[1])).collect()
}

"#,
        );
    }

    out.push_str(
        r#"#[inline(always)]
fn __po_set_grow<T: Default>(v: &mut Vec<T>, idx: usize, val: T) {
    if idx >= v.len() {
        v.resize_with(idx + 1, T::default);
    }
    v[idx] = val;
}

#[inline(always)]
fn __po_shl(a: i64, s: i64) -> i64 {
    if s < 0 || s >= 64 {
        0
    } else {
        a.wrapping_shl(s as u32)
    }
}

#[inline(always)]
fn __po_shr(a: i64, s: i64) -> i64 {
    if s < 0 || s >= 64 {
        if a < 0 { -1 } else { 0 }
    } else {
        a.wrapping_shr(s as u32)
    }
}

#[inline(always)]
fn __po_rotl(a: i64, s: i64) -> i64 {
    (a as u64).rotate_left(s.rem_euclid(64) as u32) as i64
}

#[inline(always)]
fn __po_rotr(a: i64, s: i64) -> i64 {
    (a as u64).rotate_right(s.rem_euclid(64) as u32) as i64
}

"#,
    );

    // Pass 2: emit consts first so analysis and functions know constant values & array sizes.
    for (name, ty, val) in &simplified_consts {
        out.push_str(&cg.emit_const(name, ty.as_ref(), val)?);
    }
    if !cg.consts.is_empty() {
        out.push('\n');
    }

    // Pass 2.5: whole-program static analysis (read-only slices, pure 8-bit LUTs, fixed stack arrays).
    let analysis = analyze_program(
        &prepared_fns,
        &simplified_main_stmts,
        &cg.consts,
        &cg.const_ints,
        cg.has_hex_import,
    );
    cg.fn_sigs = analysis.fn_sigs;
    cg.local_types = analysis.local_types;
    cg.lut_fns = analysis.lut_fns;
    cg.recursive_fns = analysis.recursive_fns;
    cg.const_ints = analysis.const_ints;

    // Pass 3: emit functions.
    for func in &prepared_fns {
        out.push_str(&cg.emit_fn(func)?);
    }

    // Pass 4: emit top-level statements into fn main().
    cg.cur_fn_key = "__main__".to_string();
    out.push_str("fn main() {\n");
    cg.push_scope();
    for stmt in &simplified_main_stmts {
        out.push_str(&cg.emit_stmt(&stmt.node, None, 1)?);
    }
    cg.pop_scope();
    out.push_str("}\n");

    Ok(out)
}

#[cfg(test)]
mod pre_codegen_opt_tests {
    use super::*;
    use proofoven_syntax::parse;

    fn transpile_ok(src: &str) -> String {
        let ast = parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}"));
        try_transpile_to_safe_rust(&ast, "pre_codegen_opt_test.oven")
            .unwrap_or_else(|e| panic!("transpile failed: {e}"))
    }

    #[test]
    fn simplifies_redundant_algebraic_identities_and_masks() {
        let src = r#"
const C_FOLD: Int = (10 + 20) * 2

fn f_xor_zero(x: Int) -> Int:
  return x xor 0

fn f_xor_self(x: Int) -> Int:
  return x xor x

fn f_add_zero(x: Int) -> Int:
  return (x + 0) * 1

fn f_double_mask(x: Int) -> Int:
  return (x & 0xFF) & 0xFF

fn f_double_not(b: Bool) -> Bool:
  return not (not b)

assert(C_FOLD == 60)
assert(f_xor_zero(42) == 42)
assert(f_xor_self(42) == 0)
assert(f_add_zero(99) == 99)
assert(f_double_mask(0x1234) == 0x34)
assert(f_double_not(true) == true)
"#;
        let rust = transpile_ok(src);
        assert!(
            rust.starts_with("#![forbid(unsafe_code)]"),
            "generated code must start with #![forbid(unsafe_code)]"
        );
        assert!(
            rust.contains("const C_FOLD: i64 = 60i64;"),
            "constant folding failed:\n{rust}"
        );
        assert!(
            rust.contains("fn f_xor_zero(mut x: i64) -> i64 {\n    return x;\n}"),
            "x xor 0 was not simplified:\n{rust}"
        );
        assert!(
            rust.contains("fn f_xor_self(mut x: i64) -> i64 {\n    return 0i64;\n}"),
            "x xor x was not simplified:\n{rust}"
        );
        assert!(
            rust.contains("fn f_add_zero(mut x: i64) -> i64 {\n    return x;\n}"),
            "(x + 0) * 1 was not simplified:\n{rust}"
        );
        // Double mask `(x & 0xFF) & 0xFF` must emit only a single `& 255i64`
        let mask_fn_start = rust.find("fn f_double_mask").expect("missing f_double_mask");
        let mask_fn_end = rust[mask_fn_start..].find("}\n").unwrap() + mask_fn_start;
        let mask_fn_body = &rust[mask_fn_start..mask_fn_end];
        assert_eq!(
            mask_fn_body.matches('&').count(),
            1,
            "double & 0xFF mask should collapse to a single mask:\n{mask_fn_body}"
        );
        assert!(
            rust.contains("fn f_double_not(mut b: bool) -> bool {\n    return b;\n}"),
            "not (not b) was not simplified:\n{rust}"
        );
    }

    #[test]
    fn preserves_side_effecting_calls_in_zero_and_self_identities() {
        let src = r#"
fn tick(x: Int) -> Int:
  print(x)
  return x + 1

fn keep_mul_zero(x: Int) -> Int:
  return tick(x) * 0

fn keep_xor_self(x: Int) -> Int:
  return tick(x) xor tick(x)
"#;
        let rust = transpile_ok(src);
        assert!(rust.starts_with("#![forbid(unsafe_code)]"));

        let mul_start = rust.find("fn keep_mul_zero").expect("missing keep_mul_zero");
        let mul_end = rust[mul_start..].find("}\n").unwrap() + mul_start;
        let mul_body = &rust[mul_start..mul_end];
        assert!(
            mul_body.contains("tick(x)"),
            "tick(x) * 0 must NOT drop call:\n{mul_body}"
        );

        let xor_start = rust.find("fn keep_xor_self").expect("missing keep_xor_self");
        let xor_end = rust[xor_start..].find("}\n").unwrap() + xor_start;
        let xor_body = &rust[xor_start..xor_end];
        assert_eq!(
            xor_body.matches("tick(x)").count(),
            2,
            "tick(x) xor tick(x) must NOT drop calls:\n{xor_body}"
        );
    }

    #[test]
    fn refuses_modular_ring_and_bigint_types() {
        for (ty_name, src) in [
            ("Z_26", "fn shift(x: Z_26) -> Z_26:\n  return x + 1\n"),
            ("Z_q", "fn add_mod(x: Z_q, y: Z_q) -> Z_q:\n  return x + y\n"),
            ("BigInt", "fn big_id(x: BigInt) -> BigInt:\n  return x\n"),
        ] {
            let ast = parse(src).unwrap_or_else(|e| panic!("parse failed for {ty_name}: {e:?}"));
            let err = try_transpile_to_safe_rust(&ast, "ring_test.oven")
                .expect_err(&format!("{ty_name} must be rejected instead of silently lowered to i64"));
            assert!(
                err.contains(ty_name) && err.contains("embedded-vm"),
                "unexpected error for {ty_name}: {err}"
            );
        }
    }

    #[test]
    fn preserves_trapping_div_mod_and_index_in_zero_identities() {
        let src = r#"
fn div_trap_mul_zero() -> Int:
  return (1 / 0) * 0

fn mod_trap_mul_zero() -> Int:
  return (1 % 0) * 0

fn idx_trap_mul_zero(arr: Int[4], i: Int) -> Int:
  return arr[i] * 0
"#;
        let rust = transpile_ok(src);
        assert!(rust.starts_with("#![forbid(unsafe_code)]"));

        let div_start = rust.find("fn div_trap_mul_zero").expect("missing div_trap_mul_zero");
        let div_end = rust[div_start..].find("}\n").unwrap() + div_start;
        let div_body = &rust[div_start..div_end];
        assert!(
            div_body.contains(" / "),
            "(1 / 0) * 0 must NOT be folded away:\n{div_body}"
        );

        let mod_start = rust.find("fn mod_trap_mul_zero").expect("missing mod_trap_mul_zero");
        let mod_end = rust[mod_start..].find("}\n").unwrap() + mod_start;
        let mod_body = &rust[mod_start..mod_end];
        assert!(
            mod_body.contains("rem_euclid"),
            "(1 % 0) * 0 must NOT be folded away:\n{mod_body}"
        );

        let idx_start = rust.find("fn idx_trap_mul_zero").expect("missing idx_trap_mul_zero");
        let idx_end = rust[idx_start..].find("}\n").unwrap() + idx_start;
        let idx_body = &rust[idx_start..idx_end];
        assert!(
            idx_body.contains("arr") && idx_body.contains("as usize"),
            "arr[i] * 0 must NOT be folded away:\n{idx_body}"
        );
    }

    #[test]
    fn refuses_constant_time_annotated_functions() {
        let src_at = r#"
@constant_time
fn ct_xor(a: Byte, b: Byte) -> Byte:
  return a xor b
"#;
        let ast_at = parse(src_at).expect("parse @constant_time fn");
        let err_at = try_transpile_to_safe_rust(&ast_at, "ct_test.oven")
            .expect_err("@constant_time fn must not be transpiled");
        assert!(
            err_at.contains("ct_xor") && err_at.contains("@constant_time"),
            "unexpected error for @constant_time: {err_at}"
        );

        let src_bracket = r#"
[constant_time]
fn ct_add(a: Int, b: Int) -> Int:
  return a + b
"#;
        let ast_bracket = parse(src_bracket).expect("parse [constant_time] fn");
        let err_bracket = try_transpile_to_safe_rust(&ast_bracket, "ct_bracket_test.oven")
            .expect_err("[constant_time] fn must not be transpiled");
        assert!(
            err_bracket.contains("ct_add") && err_bracket.contains("@constant_time"),
            "unexpected error for [constant_time]: {err_bracket}"
        );
    }

    #[test]
    fn synthesizes_oncelock_lut_for_pure_byte_sbox_and_avoids_clones() {
        let src = r#"
fn step_byte(x: Nat) -> Byte:
  acc = x & 0xFF
  for _ in 0..4:
    acc = ((acc << 1) xor 0x1B) & 0xFF
  return acc

fn map_block(s: Byte[*]) -> Byte[*]:
  [ step_byte(b) | b in s ]

blk = hex"00112233445566778899aabbccddeeff"
out = map_block(blk)
assert(|out| == 16)
"#;
        let rust = transpile_ok(src);
        assert!(rust.starts_with("#![forbid(unsafe_code)]"));
        assert!(
            rust.contains("OnceLock<[u8; 256]>"),
            "expected OnceLock<[u8; 256]> LUT for pure byte-domain fn:\n{rust}"
        );
        assert!(
            !rust.contains(".clone()"),
            "expected zero .clone() calls for fixed stack array pipeline:\n{rust}"
        );
        assert!(
            rust.contains("fn map_block(s: &[u8; 16]) -> [u8; 16]"),
            "expected specialized stack-array signature for map_block:\n{rust}"
        );
    }
}
