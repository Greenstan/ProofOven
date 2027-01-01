//! Shape inference helpers for `Deriver`.

use proofoven_syntax::*;

use super::types::{Deriver, Shape, TyKind};
use super::ast_math::callee_ident;

impl<'a> Deriver<'a> {
    pub(super) fn shape_from_type(&self, ty: Option<&TypeExpr>, depth: usize) -> Shape {
        if depth > 16 {
            return Shape::Unknown;
        }
        let Some(ty) = ty else {
            return Shape::Unknown;
        };
        match ty {
            TypeExpr::Bits(Some(e)) => {
                let w = self.eval_const_i128(e).unwrap_or(0);
                if w == 8 {
                    Shape::Scalar
                } else if w > 0 {
                    Shape::Bytes(Some(((w as usize) + 7) / 8))
                } else {
                    Shape::Unknown
                }
            }
            TypeExpr::Bits(None) => Shape::Bytes(None),
            TypeExpr::Word(_) => Shape::Scalar,
            TypeExpr::Array { elem, len } => {
                let inner = self.shape_from_type(Some(elem), depth + 1);
                let l = len
                    .as_ref()
                    .and_then(|e| self.eval_const_i128(e))
                    .and_then(|n| if n >= 0 { Some(n as usize) } else { None });
                Shape::List(Box::new(inner), l)
            }
            TypeExpr::Tuple(xs) => Shape::Tuple(
                xs.iter()
                    .map(|t| self.shape_from_type(Some(t), depth + 1))
                    .collect(),
            ),
            TypeExpr::Named { path, .. } => {
                let last = path.last().map(String::as_str).unwrap_or("");
                match last {
                    "Byte" => Shape::Scalar,
                    "Bytes" => Shape::Bytes(None),
                    "Int" | "Nat" => Shape::Scalar,
                    "Matrix" => Shape::Unknown,
                    _ => {
                        if let Some(alias) = self.ctx.type_aliases.get(last) {
                            self.shape_from_type(Some(alias), depth + 1)
                        } else {
                            Shape::Unknown
                        }
                    }
                }
            }
            _ => Shape::Unknown,
        }
    }

    pub(super) fn infer_shape_expr(&self, expr: &Expr) -> Shape {
        match expr {
            Expr::Ident(n) => self.var_shapes.get(n).cloned().unwrap_or(Shape::Unknown),
            Expr::Int(_) | Expr::Float(_) | Expr::Bool(_) | Expr::Bits { .. } | Expr::Card(_) => {
                Shape::Scalar
            }
            Expr::HexBytes(bs) => Shape::Bytes(Some(bs.len())),
            Expr::Str(_) => Shape::Unknown,
            Expr::List(xs) => {
                let inner = xs
                    .first()
                    .map(|e| self.infer_shape_expr(&e.node))
                    .unwrap_or(Shape::Unknown);
                Shape::List(Box::new(inner), Some(xs.len()))
            }
            Expr::Tuple(xs) => {
                Shape::Tuple(xs.iter().map(|e| self.infer_shape_expr(&e.node)).collect())
            }
            Expr::Range { .. } => Shape::List(Box::new(Shape::Scalar), None),
            Expr::Index { base, .. } => match self.infer_shape_expr(&base.node) {
                Shape::List(inner, _) => *inner,
                _ => Shape::Unknown,
            },
            Expr::Slice { base, .. } => match self.infer_shape_expr(&base.node) {
                Shape::List(inner, _) => Shape::List(inner, None),
                Shape::Bytes(_) => Shape::Bytes(None),
                _ => Shape::Unknown,
            },
            Expr::Binary { lhs, rhs, .. } => {
                let ls = self.infer_shape_expr(&lhs.node);
                if matches!(ls, Shape::Unknown) {
                    self.infer_shape_expr(&rhs.node)
                } else {
                    ls
                }
            }
            Expr::Unary { expr: e, .. } => self.infer_shape_expr(&e.node),
            Expr::Field { base, field } => {
                if field == "len" {
                    Shape::Scalar
                } else {
                    self.infer_shape_expr(&base.node)
                }
            }
            Expr::Call { callee, args, .. } => {
                if let Expr::Field { base, field } = &callee.node {
                    if matches!(field.as_str(), "map" | "map2d" | "map_deep") {
                        return self.infer_shape_expr(&base.node);
                    }
                }
                if let Some(name) = callee_ident(callee) {
                    match name.as_str() {
                        "map" | "map2d" | "map_deep" => {
                            if let Some(seq) = args.first() {
                                return self.infer_shape_expr(&seq.value.node);
                            }
                        }
                        "chunks" => {
                            if args.len() == 2 {
                                let n = self
                                    .eval_const_i128(&args[1].value)
                                    .unwrap_or(0)
                                    .max(1) as usize;
                                let s = self.infer_shape_expr(&args[0].value.node);
                                let elem = match &s {
                                    Shape::List(inner, _) => (**inner).clone(),
                                    Shape::Bytes(_) => Shape::Scalar,
                                    _ => Shape::Unknown,
                                };
                                let outer = s.inner_len().map(|len| (len + n - 1) / n);
                                return Shape::List(
                                    Box::new(Shape::List(Box::new(elem), Some(n))),
                                    outer,
                                );
                            }
                        }
                        "flatten" => {
                            if let Some(arg) = args.first() {
                                let s = self.infer_shape_expr(&arg.value.node);
                                let outer_len = s.inner_len();
                                if let Shape::List(inner, _) = s {
                                    return match *inner {
                                        Shape::List(e, len) => {
                                            let n = len.or(outer_len);
                                            Shape::List(e, n)
                                        }
                                        other => Shape::List(Box::new(other), None),
                                    };
                                }
                            }
                        }
                        "reshape" => {
                            if args.len() >= 2 {
                                let mut dims = Vec::new();
                                let mut ok = true;
                                if args.len() == 2 {
                                    if let Expr::List(ds) | Expr::Tuple(ds) = &args[1].value.node {
                                        for d in ds {
                                            if let Some(n) = self.eval_const_i128(d) {
                                                dims.push(n as usize);
                                            } else {
                                                ok = false;
                                            }
                                        }
                                    } else {
                                        ok = false;
                                    }
                                } else {
                                    for a in &args[1..] {
                                        if let Some(n) = self.eval_const_i128(&a.value) {
                                            dims.push(n as usize);
                                        } else {
                                            ok = false;
                                        }
                                    }
                                }
                                if ok && !dims.is_empty() {
                                    let elem = self
                                        .infer_shape_expr(&args[0].value.node)
                                        .inner()
                                        .cloned()
                                        .unwrap_or(Shape::Scalar);
                                    let mut sh = Shape::List(Box::new(elem), dims.pop());
                                    while let Some(d) = dims.pop() {
                                        sh = Shape::List(Box::new(sh), Some(d));
                                    }
                                    return sh;
                                }
                            }
                        }
                        "rotl" | "rotr" | "reverse" | "reversed" => {
                            if let Some(arg) = args.first() {
                                return self.infer_shape_expr(&arg.value.node);
                            }
                        }
                        "Byte" | "int" | "float" | "abs" => return Shape::Scalar,
                        "to_bytes_be" | "to_bytes_le" | "from_bits" | "to_bits"
                        | "pad_10star" | "xor_bytes" => return Shape::Bytes(None),
                        "list" | "set" | "keys" | "values" | "sort" | "filter" | "range" => {
                            return Shape::List(Box::new(Shape::Scalar), None)
                        }
                        "GF" | "Z" => return Shape::Unknown,
                        _ => {
                            if let Some(fd) = self.ctx.functions.get(&name) {
                                return self.shape_from_type(fd.ret.as_ref(), 0);
                            }
                        }
                    }
                }
                Shape::Unknown
            }
            Expr::ListComp { elem, .. } => {
                Shape::List(Box::new(self.infer_shape_expr(&elem.node)), None)
            }
            Expr::SetComp { elem, .. } => {
                Shape::List(Box::new(self.infer_shape_expr(&elem.node)), None)
            }
            Expr::IfExpr { then_expr, else_expr, .. } => {
                let a = self.infer_shape_expr(&then_expr.node);
                if matches!(a, Shape::Unknown) {
                    self.infer_shape_expr(&else_expr.node)
                } else {
                    a
                }
            }
            _ => Shape::Unknown,
        }
    }

    pub(super) fn infer_stmt_shape(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Assign { pattern, value, .. } => {
                let shape = self.infer_shape_expr(&value.node);
                match pattern {
                    Pattern::Ident(v) => {
                        let ty = self.expr_ty(value);
                        if !matches!(ty, TyKind::Unknown) {
                            self.var_types.insert(v.clone(), ty);
                        }
                        if !matches!(shape, Shape::Unknown) {
                            self.var_shapes.insert(v.clone(), shape);
                        }
                    }
                    Pattern::Tuple(ps) => {
                        if let Expr::Tuple(xs) = &value.node {
                            for (p, x) in ps.iter().zip(xs.iter()) {
                                if let Pattern::Ident(v) = p {
                                    let t = self.expr_ty(x);
                                    if !matches!(t, TyKind::Unknown) {
                                        self.var_types.insert(v.clone(), t);
                                    }
                                    let s = self.infer_shape_expr(&x.node);
                                    if !matches!(s, Shape::Unknown) {
                                        self.var_shapes.insert(v.clone(), s);
                                    }
                                }
                            }
                        } else if let Shape::Tuple(ss) = &shape {
                            for (p, s) in ps.iter().zip(ss.iter()) {
                                if let Pattern::Ident(v) = p {
                                    if !matches!(s, Shape::Unknown) {
                                        self.var_shapes.insert(v.clone(), s.clone());
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            Stmt::For { var, iter, body } => {
                if let Pattern::Ident(v) = var {
                    self.var_types.entry(v.clone()).or_insert(TyKind::Int);
                    let _ = iter;
                }
                for s in body {
                    self.infer_stmt_shape(&s.node);
                }
            }
            Stmt::If { then_branch, else_branch, .. } => {
                for s in then_branch {
                    self.infer_stmt_shape(&s.node);
                }
                if let Some(eb) = else_branch {
                    for s in eb {
                        self.infer_stmt_shape(&s.node);
                    }
                }
            }
            _ => {}
        }
    }

}
