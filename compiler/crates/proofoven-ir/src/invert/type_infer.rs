//! Type resolution and constant evaluation helpers for `Deriver`.

use num_bigint::BigInt;
use proofoven_syntax::*;

use super::types::{Deriver, Shape, Target, TyKind};
use super::ast_math::callee_ident;

impl<'a> Deriver<'a> {
    // ------------------------------------------------------------------
    // Type & shape helpers
    // ------------------------------------------------------------------
    pub(super) fn resolve_ty(&self, ty: Option<&TypeExpr>, depth: usize) -> TyKind {
        if depth > 16 {
            return TyKind::Unknown;
        }
        let Some(ty) = ty else {
            return TyKind::Unknown;
        };
        match ty {
            TypeExpr::Bits(Some(e)) => {
                let w = self.eval_const_i128(e).unwrap_or(0);
                if w == 8 {
                    TyKind::Byte
                } else if w > 0 {
                    TyKind::Bits(w as u32)
                } else {
                    TyKind::Unknown
                }
            }
            TypeExpr::Bits(None) => TyKind::Unknown,
            TypeExpr::Word(e) => {
                let w = self.eval_const_i128(e).unwrap_or(0);
                if w > 0 {
                    TyKind::Word(w as u32)
                } else {
                    TyKind::Unknown
                }
            }
            TypeExpr::Array { elem, len } => {
                let inner = self.resolve_ty(Some(elem), depth + 1);
                let l = len
                    .as_ref()
                    .and_then(|e| self.eval_const_i128(e))
                    .and_then(|n| if n >= 0 { Some(n as usize) } else { None });
                TyKind::Array(Box::new(inner), l)
            }
            TypeExpr::Tuple(xs) => TyKind::Tuple(
                xs.iter()
                    .map(|t| self.resolve_ty(Some(t), depth + 1))
                    .collect(),
            ),
            TypeExpr::Named { path, args } => {
                let last = path.last().map(String::as_str).unwrap_or("");
                match last {
                    "Int" | "Nat" => return TyKind::Int,
                    "Byte" => return TyKind::Byte,
                    "Matrix" => return TyKind::Matrix,
                    "Bytes" => return TyKind::Array(Box::new(TyKind::Byte), None),
                    _ => {}
                }
                if let Some(rest) = last.strip_prefix("Z_").or_else(|| last.strip_prefix("F_")) {
                    if let Ok(n) = rest.parse::<i128>() {
                        if n > 0 {
                            return TyKind::Ring(BigInt::from(n));
                        }
                    }
                }
                if (last == "Z" || last == "F") && args.len() == 1 {
                    match &args[0] {
                        TypeArg::Expr(e) => {
                            if let Some(n) = self.eval_const_i128(e) {
                                if n > 0 {
                                    return TyKind::Ring(BigInt::from(n));
                                }
                            } else if let Expr::Ident(cname) = &e.node {
                                if let Some(cval) = self.ctx.consts.get(cname) {
                                    if let Some(big) = self.eval_const_bigint(cval) {
                                        if big > BigInt::from(0) {
                                            return TyKind::Ring(big);
                                        }
                                    }
                                }
                            }
                        }
                        TypeArg::Type(TypeExpr::Named { path: apath, args: aargs })
                            if aargs.is_empty() && apath.len() == 1 =>
                        {
                            let cname = &apath[0];
                            if let Some(cval) = self.ctx.consts.get(cname) {
                                if let Some(big) = self.eval_const_bigint(cval) {
                                    if big > BigInt::from(0) {
                                        return TyKind::Ring(big);
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
                if last == "GF" && !args.is_empty() {
                    if let TypeArg::Expr(e) = &args[0] {
                        if let Some(order) = self.eval_const_i128(e) {
                            if order >= 2 && (order & (order - 1)) == 0 {
                                let deg = (127 - order.leading_zeros()) as u32;
                                let mask = if deg >= 64 { u64::MAX } else { (1u64 << deg) - 1 };
                                let poly = if let Some(TypeArg::Expr(pe)) = args.get(1) {
                                    self.eval_const_i128(pe).unwrap_or(0x11b) as u64 & mask
                                } else if deg == 8 {
                                    0x11b
                                } else {
                                    0
                                };
                                return TyKind::GF { deg, poly };
                            }
                        }
                    }
                }
                if let Some((deg, poly)) = self.ctx.gf_fields.get(last) {
                    return TyKind::GF {
                        deg: *deg as u32,
                        poly: *poly,
                    };
                }
                if let Some(alias) = self.ctx.type_aliases.get(last) {
                    return self.resolve_ty(Some(alias), depth + 1);
                }
                if let Some(expr) = self.ctx.consts.get(last) {
                    if let Some(t) = self.ty_from_gf_call(expr) {
                        return t;
                    }
                }
                TyKind::Unknown
            }
            _ => TyKind::Unknown,
        }
    }

    fn ty_from_gf_call(&self, expr: &Spanned<Expr>) -> Option<TyKind> {
        if let Expr::Call { callee, args, .. } = &expr.node {
            if callee_ident(callee).as_deref() == Some("GF") && !args.is_empty() {
                if let Some(order) = self.eval_const_i128(&args[0].value) {
                    if order >= 2 && (order & (order - 1)) == 0 {
                        let deg = (127 - order.leading_zeros()) as u32;
                        let mask = if deg >= 64 { u64::MAX } else { (1u64 << deg) - 1 };
                        let poly = if let Some(a1) = args.get(1) {
                            self.eval_const_i128(&a1.value).unwrap_or(0x11b) as u64 & mask
                        } else if deg == 8 {
                            0x11b
                        } else {
                            0
                        };
                        return Some(TyKind::GF { deg, poly });
                    }
                }
            }
        }
        None
    }


    pub(super) fn expr_ty(&self, expr: &Spanned<Expr>) -> TyKind {
        match &expr.node {
            Expr::Ident(n) => self.var_types.get(n).cloned().unwrap_or(TyKind::Unknown),
            Expr::Int(_) => TyKind::Int,
            Expr::Bits { width: Some(w), .. } => {
                if *w == 8 {
                    TyKind::Byte
                } else {
                    TyKind::Bits(*w as u32)
                }
            }
            Expr::HexBytes(_) => TyKind::Array(Box::new(TyKind::Byte), None),
            Expr::Unary { expr: e, .. } => self.expr_ty(e),
            Expr::Binary { op, lhs, rhs } => {
                let lt = self.expr_ty(lhs);
                let rt = self.expr_ty(rhs);
                match op {
                    BinOp::Mod => {
                        if matches!(lt, TyKind::Int) && matches!(rt, TyKind::Int) {
                            TyKind::Int
                        } else if matches!(lt, TyKind::Unknown) {
                            rt
                        } else {
                            lt
                        }
                    }
                    BinOp::Add | BinOp::Sub | BinOp::Mul => {
                        if matches!(lt, TyKind::GF { .. }) {
                            lt
                        } else if matches!(rt, TyKind::GF { .. }) {
                            rt
                        } else if matches!(lt, TyKind::Ring(_)) {
                            lt
                        } else if matches!(rt, TyKind::Ring(_)) {
                            rt
                        } else if matches!(lt, TyKind::Word(_)) {
                            lt
                        } else if matches!(rt, TyKind::Word(_)) {
                            rt
                        } else if matches!(lt, TyKind::Array(_, _)) {
                            lt
                        } else if matches!(rt, TyKind::Array(_, _)) {
                            rt
                        } else if matches!(lt, TyKind::Byte) {
                            lt
                        } else {
                            rt
                        }
                    }
                    BinOp::Xor | BinOp::BitAnd | BinOp::BitOr | BinOp::RotL | BinOp::RotR
                    | BinOp::Shl | BinOp::Shr => {
                        if matches!(lt, TyKind::Unknown) {
                            rt
                        } else {
                            lt
                        }
                    }
                    _ => TyKind::Unknown,
                }
            }
            Expr::Index { base, .. } => match self.expr_ty(base) {
                TyKind::Array(inner, _) => *inner,
                TyKind::Bits(_) => TyKind::Int,
                _ => TyKind::Unknown,
            },
            Expr::Slice { base, .. } => self.expr_ty(base),
            Expr::Card(_) => TyKind::Int,
            Expr::Tuple(xs) => TyKind::Tuple(xs.iter().map(|x| self.expr_ty(x)).collect()),
            Expr::List(xs) => {
                let inner = xs.first().map(|x| self.expr_ty(x)).unwrap_or(TyKind::Unknown);
                TyKind::Array(Box::new(inner), Some(xs.len()))
            }
            Expr::ListComp { elem, .. } => TyKind::Array(Box::new(self.expr_ty(elem)), None),
            Expr::Call { callee, args, .. } => {
                if let Expr::Field { base, field } = &callee.node {
                    if matches!(field.as_str(), "map" | "map2d" | "map_deep") {
                        return self.expr_ty(base);
                    }
                    if field == "len" {
                        return TyKind::Int;
                    }
                }
                if let Some(name) = callee_ident(callee) {
                    if let Some((deg, poly)) = self.ctx.gf_fields.get(&name) {
                        if !self.ctx.functions.contains_key(&name) {
                            return TyKind::GF {
                                deg: *deg as u32,
                                poly: *poly,
                            };
                        }
                    }
                    if let Some(e) = self.ctx.consts.get(&name) {
                        if let Some(t) = self.ty_from_gf_call(e) {
                            return t;
                        }
                    }
                    match name.as_str() {
                        "Byte" => return TyKind::Byte,
                        "GF" if !args.is_empty() => {
                            if let Some(order) = self.eval_const_i128(&args[0].value) {
                                if order >= 2 && (order & (order - 1)) == 0 {
                                    let deg = (127 - order.leading_zeros()) as u32;
                                    let mask =
                                        if deg >= 64 { u64::MAX } else { (1u64 << deg) - 1 };
                                    let poly = args
                                        .get(1)
                                        .and_then(|a| self.eval_const_i128(&a.value))
                                        .unwrap_or(0x11b) as u64
                                        & mask;
                                    return TyKind::GF { deg, poly };
                                }
                            }
                        }
                        "Z" if !args.is_empty() => {
                            if let Some(n) = self.eval_const_i128(&args[0].value) {
                                if n > 0 {
                                    return TyKind::Ring(BigInt::from(n));
                                }
                            }
                        }
                        "chunks" => {
                            let s = args.first().map(|a| self.infer_shape_expr(&a.value.node));
                            if matches!(s, Some(Shape::List(_, _))) {
                                return TyKind::Array(Box::new(TyKind::Unknown), None);
                            }
                        }
                        "flatten" => {
                            if let Some(arg) = args.first() {
                                let s = self.infer_shape_expr(&arg.value.node);
                                if let Shape::List(inner, _) = s {
                                    if matches!(*inner, Shape::List(_, _)) {
                                        return TyKind::Array(Box::new(TyKind::Unknown), None);
                                    }
                                }
                            }
                        }
                        "rotl" | "rotr" | "reverse" | "reversed" | "map" | "map2d"
                        | "map_deep" => {
                            if let Some(a) = args.first() {
                                return self.expr_ty(&a.value);
                            }
                        }
                        "len" => return TyKind::Int,
                        "int" | "float" => return TyKind::Int,
                        "to_bytes_be" | "to_bytes_le" | "from_bits" | "pad_10star" => {
                            return TyKind::Array(Box::new(TyKind::Byte), None)
                        }
                        _ => {
                            if let Some(fd) = self.ctx.functions.get(&name) {
                                return self.resolve_ty(fd.ret.as_ref(), 0);
                            }
                        }
                    }
                }
                TyKind::Unknown
            }
            Expr::Field { base, field } => {
                if field == "len" {
                    TyKind::Int
                } else {
                    self.expr_ty(base)
                }
            }
            Expr::IfExpr { then_expr, else_expr, .. } => {
                let t = self.expr_ty(then_expr);
                if matches!(t, TyKind::Unknown) {
                    self.expr_ty(else_expr)
                } else {
                    t
                }
            }
            _ => TyKind::Unknown,
        }
    }

    pub(super) fn target_type(&self, target: &Target) -> TyKind {
        match target {
            Target::Var(v) => self.var_types.get(v).cloned().unwrap_or(TyKind::Unknown),
            Target::Index { base, .. } => match self.var_types.get(base) {
                Some(TyKind::Array(inner, _)) => (**inner).clone(),
                _ => TyKind::Unknown,
            },
        }
    }

    pub(super) fn eval_const_i128(&self, expr: &Spanned<Expr>) -> Option<i128> {
        self.eval_const_i128_depth(expr, 0)
    }

    fn eval_const_i128_depth(&self, expr: &Spanned<Expr>, depth: usize) -> Option<i128> {
        if depth > 16 {
            return None;
        }
        match &expr.node {
            Expr::Int(n) => Some(*n),
            Expr::Bits { raw, .. } => {
                let cleaned: String = raw.chars().filter(|c| *c != '_').collect();
                if let Some(hex) = cleaned
                    .strip_prefix("0x")
                    .or_else(|| cleaned.strip_prefix("0X"))
                {
                    i128::from_str_radix(hex, 16).ok()
                } else if let Some(bin) = cleaned
                    .strip_prefix("0b")
                    .or_else(|| cleaned.strip_prefix("0B"))
                {
                    i128::from_str_radix(bin, 2).ok()
                } else {
                    cleaned.parse::<i128>().ok()
                }
            }
            Expr::Unary { op: UnaryOp::Neg, expr: e } => {
                self.eval_const_i128_depth(e, depth + 1).map(|v| -v)
            }
            Expr::Binary { op, lhs, rhs } => {
                let a = self.eval_const_i128_depth(lhs, depth + 1)?;
                let b = self.eval_const_i128_depth(rhs, depth + 1)?;
                match op {
                    BinOp::Add => a.checked_add(b),
                    BinOp::Sub => a.checked_sub(b),
                    BinOp::Mul => a.checked_mul(b),
                    BinOp::Div if b != 0 => Some(a.div_euclid(b)),
                    BinOp::Mod if b != 0 => Some(a.rem_euclid(b)),
                    BinOp::Pow if (0..=63).contains(&b) => a.checked_pow(b as u32),
                    BinOp::Xor => Some(a ^ b),
                    _ => None,
                }
            }
            Expr::Ident(n) => self
                .local_consts
                .get(n)
                .or_else(|| self.ctx.consts.get(n))
                .and_then(|e| self.eval_const_i128_depth(e, depth + 1)),
            _ => None,
        }
    }

    pub(super) fn eval_const_bigint(&self, expr: &Spanned<Expr>) -> Option<BigInt> {
        self.eval_const_bigint_depth(expr, 0)
    }

    fn eval_const_bigint_depth(&self, expr: &Spanned<Expr>, depth: usize) -> Option<BigInt> {
        if depth > 16 {
            return None;
        }
        self.eval_const_i128_depth(expr, depth)
            .map(BigInt::from)
            .or_else(|| match &expr.node {
                Expr::BigInt(raw) => {
                    let cleaned: String = raw.chars().filter(|&c| c != '_').collect();
                    if let Some(hex) = cleaned
                        .strip_prefix("0x")
                        .or_else(|| cleaned.strip_prefix("0X"))
                    {
                        BigInt::parse_bytes(hex.as_bytes(), 16)
                    } else if let Some(bin) = cleaned
                        .strip_prefix("0b")
                        .or_else(|| cleaned.strip_prefix("0B"))
                    {
                        BigInt::parse_bytes(bin.as_bytes(), 2)
                    } else {
                        BigInt::parse_bytes(cleaned.as_bytes(), 10)
                    }
                }
                Expr::Ident(n) => self
                    .local_consts
                    .get(n)
                    .or_else(|| self.ctx.consts.get(n))
                    .and_then(|e| self.eval_const_bigint_depth(e, depth + 1)),
                _ => None,
            })
    }

}
