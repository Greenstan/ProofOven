//! Stage B: Pure `#![forbid(unsafe_code)]` Native Rust transpiler.
//!
//! Transpiles pure, typed `.oven` programs into zero-dependency standalone
//! Rust source code that compiles directly with `rustc --edition=2021 -O`.
//! Programs using protocol/cryptographic-game/probabilistic/FFI constructs
//! outside this subset return `Err(reason)` so `cook.rs` transparently falls
//! back to the embedded `proofoven-eval` runner.

use proofoven_syntax::{
    BinOp, Expr, ImportItem, Pattern, SourceFile, Spanned, Stmt, TopDecl, TypeExpr, UnaryOp,
};
use std::collections::HashMap;
use std::fmt::Write as _;

/// Minimal static type representation for generated Rust code.
#[derive(Debug, Clone, PartialEq, Eq)]
enum RustType {
    U8,
    I64,
    Bool,
    Str,
    Vec(Box<RustType>),
    Array(Box<RustType>, usize),
    Tuple(Vec<RustType>),
    Unit,
}

impl RustType {
    fn is_int(&self) -> bool {
        matches!(self, RustType::U8 | RustType::I64)
    }

    fn is_copy(&self) -> bool {
        match self {
            RustType::U8 | RustType::I64 | RustType::Bool | RustType::Unit => true,
            RustType::Str | RustType::Vec(_) => false,
            RustType::Array(elem, _) => elem.is_copy(),
            RustType::Tuple(elems) => elems.iter().all(RustType::is_copy),
        }
    }

    fn to_rust_str(&self) -> String {
        match self {
            RustType::U8 => "u8".to_string(),
            RustType::I64 => "i64".to_string(),
            RustType::Bool => "bool".to_string(),
            RustType::Str => "String".to_string(),
            RustType::Vec(elem) => format!("Vec<{}>", elem.to_rust_str()),
            RustType::Array(elem, n) => format!("[{}; {n}]", elem.to_rust_str()),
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

struct Codegen {
    fn_sigs: HashMap<String, FnSig>,
    consts: HashMap<String, RustType>,
    scopes: Vec<HashMap<String, RustType>>,
    has_hex_import: bool,
    tmp_counter: usize,
}

impl Codegen {
    fn new() -> Self {
        Self {
            fn_sigs: HashMap::new(),
            consts: HashMap::new(),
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
                    name if name.starts_with("Z_") => Ok(RustType::I64),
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
            (RustType::Array(a, _), RustType::Vec(b)) if a == b => {
                Ok(format!("({code}).to_vec()"))
            }
            (RustType::Vec(a), RustType::Vec(b)) => {
                let inner = self.coerce("__po_x".to_string(), a, b)?;
                Ok(format!(
                    "({code}).into_iter().map(|__po_x| {inner}).collect::<Vec<{}>>()",
                    b.to_rust_str()
                ))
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

        self.consts.insert(name.to_string(), final_ty.clone());
        Ok(format!(
            "const {name}: {} = {final_code};\n",
            final_ty.to_rust_str()
        ))
    }

    fn emit_fn(
        &mut self,
        name: &str,
        params: &[proofoven_syntax::Param],
        ret_ann: Option<&TypeExpr>,
        body: &[Spanned<Stmt>],
    ) -> Result<String, String> {
        let sig = self
            .fn_sigs
            .get(name)
            .cloned()
            .ok_or_else(|| format!("missing signature for fn `{name}`"))?;

        let mut param_strs = Vec::with_capacity(params.len());
        self.push_scope();
        for (p, ty) in params.iter().zip(sig.params.iter()) {
            self.define_var(&p.name, ty.clone());
            param_strs.push(format!("mut {}: {}", p.name, ty.to_rust_str()));
        }

        let mut out = String::new();
        writeln!(
            &mut out,
            "fn {name}({}) -> {} {{",
            param_strs.join(", "),
            sig.ret.to_rust_str()
        )
        .unwrap();

        let body_len = body.len();
        for (i, stmt) in body.iter().enumerate() {
            let is_last = i + 1 == body_len;
            if is_last && sig.ret != RustType::Unit {
                if let Stmt::Expr(expr) = &stmt.node {
                    let (ec, et) = self.emit_expr(&expr.node, Some(&sig.ret))?;
                    let coerced = self.coerce(ec, &et, &sig.ret)?;
                    writeln!(&mut out, "    {coerced}").unwrap();
                    continue;
                }
            }
            let s_code = self.emit_stmt(&stmt.node, Some(&sig.ret), 1)?;
            out.push_str(&s_code);
        }

        // Handle void functions cleanly; non-void must have returned or had tail expr.
        let _ = ret_ann;
        out.push_str("}\n\n");
        self.pop_scope();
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
                        let hint = expected_ty.as_ref().or(existing.as_ref());
                        let (expr_code, expr_ty) = self.emit_expr(&value.node, hint)?;
                        if let Some(target_ty) = existing {
                            let coerced = self.coerce(expr_code, &expr_ty, &target_ty)?;
                            Ok(format!("{pad}{name} = {coerced};\n"))
                        } else if let Some(target_ty) = expected_ty {
                            let coerced = self.coerce(expr_code, &expr_ty, &target_ty)?;
                            self.define_var(name, target_ty.clone());
                            Ok(format!(
                                "{pad}let mut {name}: {} = {coerced};\n",
                                target_ty.to_rust_str()
                            ))
                        } else {
                            self.define_var(name, expr_ty.clone());
                            Ok(format!(
                                "{pad}let mut {name}: {} = {expr_code};\n",
                                expr_ty.to_rust_str()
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
                        let elem_ty = match base_ty {
                            RustType::Vec(e) => *e,
                            _ => {
                                return Err(format!(
                                    "cannot index-assign into non-Vec `{base}` of type {}",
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
                        Ok(format!(
                            "{pad}let {idx_tmp}: usize = ({idx_code}) as usize;\n{pad}let {val_tmp} = {coerced_val};\n{pad}__po_set_grow(&mut {base}, {idx_tmp}, {val_tmp});\n"
                        ))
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
                                        self.define_var(n, t.clone());
                                        writeln!(
                                            &mut out,
                                            "{pad}let mut {n}: {} = {tmp}.{i};",
                                            t.to_rust_str()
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
                let (bind_name, iter_code, elem_ty) = self.emit_for_header(var, &iter.node)?;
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
                    let (code, ty) = self.emit_expr(&a.node, None)?;
                    if ty == RustType::Str {
                        fmts.push("{}");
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

    fn emit_for_header(
        &mut self,
        var: &Pattern,
        iter: &Expr,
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
                Ok((
                    bind_name,
                    format!("(({sc}) as i64){op}(({ec}) as i64)"),
                    RustType::I64,
                ))
            }
            other => {
                let (ic, it) = self.emit_expr(other, None)?;
                let elem_ty = match it {
                    RustType::Vec(e) | RustType::Array(e, _) => *e,
                    _ => return Err("for-loop iterable must be range or array".to_string()),
                };
                Ok((bind_name, format!("({ic}).into_iter()"), elem_ty))
            }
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
                Ok((format!("vec![{}]", parts.join(", ")), RustType::Vec(Box::new(RustType::U8))))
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
                        Ok((format!("(-(({ic}) as i64))"), RustType::I64))
                    }
                    UnaryOp::BitNot => {
                        if !it.is_int() {
                            return Err("unary `~` requires integer".to_string());
                        }
                        Ok((format!("(!(({ic}) as i64))"), RustType::I64))
                    }
                    UnaryOp::Not => {
                        if it != RustType::Bool {
                            return Err("unary `not` requires Bool".to_string());
                        }
                        Ok((format!("(!({ic}))"), RustType::Bool))
                    }
                }
            }
            Expr::Binary { op, lhs, rhs } => self.emit_binary(*op, &lhs.node, &rhs.node),
            Expr::List(items) => {
                let elem_hint = match hint {
                    Some(RustType::Vec(e)) | Some(RustType::Array(e, _)) => Some(e.as_ref()),
                    _ => None,
                };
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
                    types[0].clone()
                };
                let coerced: Result<Vec<String>, String> = codes
                    .into_iter()
                    .zip(types.iter())
                    .map(|(c, t)| self.coerce(c, t, &elem_ty))
                    .collect();
                Ok((
                    format!("vec![{}]", coerced?.join(", ")),
                    RustType::Vec(Box::new(elem_ty)),
                ))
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
                let (bc, bt) = self.emit_expr(&base.node, None)?;
                let elem_ty = match bt {
                    RustType::Vec(e) | RustType::Array(e, _) => *e,
                    _ => return Err("cannot index non-array value".to_string()),
                };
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
                let (bc, bt) = self.emit_expr(&base.node, None)?;
                let elem_ty = match bt {
                    RustType::Vec(e) | RustType::Array(e, _) => *e,
                    _ => return Err("cannot slice non-array value".to_string()),
                };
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
                let (ic, it) = self.emit_expr(&inner.node, None)?;
                match it {
                    RustType::Vec(_) | RustType::Array(_, _) | RustType::Str => {
                        Ok((format!("(({ic}).len() as i64)"), RustType::I64))
                    }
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
                            let (ac, at) = self.emit_expr(&args[0].value.node, Some(&RustType::Str))?;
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
                    let (ac, at) = self.emit_expr(&args[0].value.node, None)?;
                    return match at {
                        RustType::Vec(_) | RustType::Array(_, _) | RustType::Str => {
                            Ok((format!("(({ac}).len() as i64)"), RustType::I64))
                        }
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
                    let (ac, at) = self.emit_expr(&a.value.node, Some(expected))?;
                    arg_codes.push(self.coerce(ac, &at, expected)?);
                }
                Ok((format!("{name}({})", arg_codes.join(", ")), sig.ret))
            }
            Expr::ListComp {
                elem,
                var,
                iter,
                filter,
            } => {
                let elem_hint = match hint {
                    Some(RustType::Vec(e)) | Some(RustType::Array(e, _)) => Some(e.as_ref()),
                    _ => None,
                };
                let (bind_name, iter_code, iter_elem_ty) = self.emit_for_header(var, &iter.node)?;
                self.push_scope();
                if bind_name != "_" {
                    self.define_var(&bind_name, iter_elem_ty);
                }
                let filter_code = match filter {
                    Some(f) => {
                        let (fc, ft) = self.emit_expr(&f.node, Some(&RustType::Bool))?;
                        if ft != RustType::Bool {
                            self.pop_scope();
                            return Err("list comprehension filter must be Bool".to_string());
                        }
                        Some(fc)
                    }
                    None => None,
                };
                let (ec, et) = self.emit_expr(&elem.node, elem_hint)?;
                self.pop_scope();
                let final_elem_ty = elem_hint.cloned().unwrap_or_else(|| et.clone());
                let coerced_elem = self.coerce(ec, &et, &final_elem_ty)?;
                let push_stmt = match filter_code {
                    Some(fc) => format!("if {fc} {{ __po_acc.push({coerced_elem}); }}"),
                    None => format!("__po_acc.push({coerced_elem});"),
                };
                let code = format!(
                    "{{ let mut __po_acc: Vec<{}> = Vec::new(); for {bind_name} in {iter_code} {{ {push_stmt} }} __po_acc }}",
                    final_elem_ty.to_rust_str()
                );
                Ok((code, RustType::Vec(Box::new(final_elem_ty))))
            }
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
                let res_ty = hint.cloned().unwrap_or_else(|| tt.clone());
                let tc = self.coerce(tc, &tt, &res_ty)?;
                let ec = self.coerce(ec, &et, &res_ty)?;
                Ok((format!("(if {cc} {{ {tc} }} else {{ {ec} }})"), res_ty))
            }
            other => Err(format!("unsupported expression: {other:?}")),
        }
    }

    fn emit_binary(
        &mut self,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
    ) -> Result<(String, RustType), String> {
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
                let l = format!("(({lc}) as i64)");
                let r = format!("(({rc}) as i64)");
                let code = match op {
                    BinOp::Add => format!("({l}.wrapping_add({r}))"),
                    BinOp::Sub => format!("({l}.wrapping_sub({r}))"),
                    BinOp::Mul => format!("({l}.wrapping_mul({r}))"),
                    BinOp::Div => format!("({l} / {r})"),
                    BinOp::Mod => format!("({l}.rem_euclid({r}))"),
                    BinOp::BitAnd => format!("({l} & {r})"),
                    BinOp::BitOr => format!("({l} | {r})"),
                    BinOp::Xor => format!("({l} ^ {r})"),
                    BinOp::Shl => format!("__po_shl({l}, {r})"),
                    BinOp::Shr => format!("__po_shr({l}, {r})"),
                    BinOp::RotL => format!("__po_rotl({l}, {r})"),
                    BinOp::RotR => format!("__po_rotr({l}, {r})"),
                    _ => unreachable!(),
                };
                Ok((code, RustType::I64))
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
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
                    Ok((
                        format!("((({lc}) as i64) {sym} (({rc}) as i64))"),
                        RustType::Bool,
                    ))
                } else if lt == rt {
                    Ok((format!("(({lc}) {sym} ({rc}))"), RustType::Bool))
                } else {
                    Err(format!(
                        "cannot compare `{}` and `{}`",
                        lt.to_rust_str(),
                        rt.to_rust_str()
                    ))
                }
            }
            BinOp::And | BinOp::Or => {
                if lt != RustType::Bool || rt != RustType::Bool {
                    return Err(format!("logical op {op:?} requires Bool operands"));
                }
                let sym = if op == BinOp::And { "&&" } else { "||" };
                Ok((format!("(({lc}) {sym} ({rc}))"), RustType::Bool))
            }
            BinOp::Concat => match (&lt, &rt) {
                (RustType::Vec(a), RustType::Vec(b)) if a == b => Ok((
                    format!("{{ let mut __po_c = {lc}; __po_c.extend({rc}); __po_c }}"),
                    lt,
                )),
                _ => Err("concat `||` requires matching Vec operands".to_string()),
            },
            other => Err(format!("unsupported binary op: {other:?}")),
        }
    }
}

/// Attempt to transpile a pure typed ProofOven AST into standalone safe Rust.
///
/// The emitted source begins with `#![forbid(unsafe_code)]`, has zero external
/// crate dependencies, and compiles cleanly via `rustc --edition=2021 -O`.
pub fn try_transpile_to_safe_rust(ast: &SourceFile, source_name: &str) -> Result<String, String> {
    let mut cg = Codegen::new();

    // Pass 1: validate top-level declarations and collect function signatures.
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
            TopDecl::Const { .. } => {}
            TopDecl::Fn {
                name, params, ret, ..
            } => {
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
                cg.fn_sigs.insert(
                    name.clone(),
                    FnSig {
                        params: param_tys,
                        ret: ret_ty,
                    },
                );
            }
            TopDecl::Stmt(_) => {}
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
            r#"#[inline]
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
        r#"#[inline]
fn __po_set_grow<T: Default>(v: &mut Vec<T>, idx: usize, val: T) {
    if idx >= v.len() {
        v.resize_with(idx + 1, T::default);
    }
    v[idx] = val;
}

#[inline]
fn __po_shl(a: i64, s: i64) -> i64 {
    if s < 0 || s >= 64 {
        0
    } else {
        a.wrapping_shl(s as u32)
    }
}

#[inline]
fn __po_shr(a: i64, s: i64) -> i64 {
    if s < 0 || s >= 64 {
        if a < 0 { -1 } else { 0 }
    } else {
        a.wrapping_shr(s as u32)
    }
}

#[inline]
fn __po_rotl(a: i64, s: i64) -> i64 {
    (a as u64).rotate_left(s.rem_euclid(64) as u32) as i64
}

#[inline]
fn __po_rotr(a: i64, s: i64) -> i64 {
    (a as u64).rotate_right(s.rem_euclid(64) as u32) as i64
}

"#,
    );

    // Pass 2: emit consts first so functions can reference them.
    for item in &ast.items {
        if let TopDecl::Const { name, ty, value } = &item.node {
            out.push_str(&cg.emit_const(name, ty.as_ref(), value)?);
        }
    }
    if !cg.consts.is_empty() {
        out.push('\n');
    }

    // Pass 3: emit functions.
    for item in &ast.items {
        if let TopDecl::Fn {
            name,
            params,
            ret,
            body,
            ..
        } = &item.node
        {
            out.push_str(&cg.emit_fn(name, params, ret.as_ref(), body)?);
        }
    }

    // Pass 4: emit top-level statements into fn main().
    out.push_str("fn main() {\n");
    cg.push_scope();
    for item in &ast.items {
        if let TopDecl::Stmt(stmt) = &item.node {
            out.push_str(&cg.emit_stmt(stmt, None, 1)?);
        }
    }
    cg.pop_scope();
    out.push_str("}\n");

    Ok(out)
}
