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
        | Expr::Realizes { .. } => false,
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
                attrs,
                name,
                params,
                ret,
                ..
            } => {
                if has_constant_time_attr(attrs) {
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
            let simplified = simplify_expr(value, 0);
            out.push_str(&cg.emit_const(name, ty.as_ref(), &simplified)?);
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
            let simplified_body = simplify_stmts(body);
            out.push_str(&cg.emit_fn(name, params, ret.as_ref(), &simplified_body)?);
        }
    }

    // Pass 4: emit top-level statements into fn main().
    out.push_str("fn main() {\n");
    cg.push_scope();
    for item in &ast.items {
        if let TopDecl::Stmt(stmt) = &item.node {
            let simplified = simplify_stmt(&Spanned::new(stmt.clone(), item.span));
            out.push_str(&cg.emit_stmt(&simplified.node, None, 1)?);
        }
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
            idx_body.contains("arr.clone()") && idx_body.contains("as usize"),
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
}
