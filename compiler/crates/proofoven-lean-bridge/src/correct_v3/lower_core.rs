//! `Lowerer` binder allocation, shape inference, ring lowering, and expression entry point.

use super::normalize::{sort_pair, strip_mod_q};
use super::shapes::{collect_free_c_vars, CompState, LowerShape, Lowerer};
use proofoven_certcheck::core_v3_correct::CExpr;
use proofoven_ir::type_canon::eval_const_u128;
use proofoven_syntax::{BinOp, Expr, UnaryOp};
use std::collections::BTreeMap;

impl Lowerer {
    /// Choose a binder name that will not capture any variable already active in
    /// `self.bound_c_vars` or free in `env` (`DEEP-KRN-10`, `AUD-COR-40`).
    pub(super) fn fresh_binder(&mut self, preferred: &str, env: &BTreeMap<String, CExpr>) -> String {
        let mut used = self.bound_c_vars.clone();
        for v in env.values() {
            collect_free_c_vars(v, &mut used);
        }
        if !used.contains(preferred) {
            return preferred.to_string();
        }
        loop {
            self.fresh_counter += 1;
            let cand = format!("{preferred}__{}", self.fresh_counter);
            if !used.contains(&cand) {
                return cand;
            }
        }
    }
    pub(super) fn infer_shape(
        &self,
        expr: &Expr,
        shapes: &BTreeMap<String, LowerShape>,
        comp: Option<&CompState>,
    ) -> LowerShape {
        match expr {
            Expr::Ident(n) => shapes.get(n).cloned().unwrap_or(LowerShape::Scalar),
            Expr::Int(_) | Expr::BigInt(_) | Expr::Bool(_) | Expr::Float(_)
            | Expr::Str(_) | Expr::Bits { .. } | Expr::Card(_) => LowerShape::Scalar,
            Expr::HexBytes(bs) => LowerShape::List(
                Box::new(LowerShape::Scalar),
                Some(bs.len() as u64),
            ),
            Expr::Unary { op, expr } => match op {
                UnaryOp::Not => LowerShape::Scalar,
                _ => self.infer_shape(&expr.node, shapes, comp),
            },
            Expr::Binary { op, lhs, rhs } => {
                let ls = self.infer_shape(&lhs.node, shapes, comp);
                let rs = self.infer_shape(&rhs.node, shapes, comp);
                match op {
                    // RT3-1-3: `a % q` evaluates to an integer in `0..q`, NEVER a contagious
                    // `LowerShape::Ring(q)` that silently reduces enclosing unreduced `+`/`-`/`*`!
                    BinOp::Mod => LowerShape::Scalar,
                    BinOp::Add | BinOp::Sub | BinOp::Mul => {
                        match (ls.ring_mod(), rs.ring_mod()) {
                            (Some(lq), Some(rq)) if lq == rq => LowerShape::Ring(lq),
                            _ => LowerShape::Scalar,
                        }
                    }
                    BinOp::Xor => {
                        if ls.is_list() {
                            ls
                        } else if rs.is_list() {
                            rs
                        } else {
                            LowerShape::Scalar
                        }
                    }
                    _ => LowerShape::Scalar,
                }
            }
            Expr::Tuple(xs) => match xs.as_slice() {
                [a, b] => LowerShape::Pair(
                    Box::new(self.infer_shape(&a.node, shapes, comp)),
                    Box::new(self.infer_shape(&b.node, shapes, comp)),
                ),
                [one] => self.infer_shape(&one.node, shapes, comp),
                _ => LowerShape::Scalar,
            },
            Expr::List(xs) => {
                let elem = xs
                    .first()
                    .map(|x| self.infer_shape(&x.node, shapes, comp))
                    .unwrap_or(LowerShape::Scalar);
                LowerShape::List(Box::new(elem), Some(xs.len() as u64))
            }
            Expr::Index { base, .. } => match self.infer_shape(&base.node, shapes, comp) {
                LowerShape::List(elem, _) => *elem,
                _ => LowerShape::Scalar,
            },
            Expr::ListComp { .. } => LowerShape::List(Box::new(LowerShape::Scalar), None),
            Expr::Call { callee, args, .. } => {
                if let Expr::Field { base, field } = &callee.node {
                    if field == "map" {
                        return self.infer_shape(&base.node, shapes, comp);
                    }
                    return LowerShape::Scalar;
                }
                if let Expr::Ident(name) = &callee.node {
                    match name.as_str() {
                        "bytes" => args
                            .first()
                            .map(|a| self.infer_shape(&a.value.node, shapes, comp))
                            .unwrap_or(LowerShape::Scalar),
                        "len" => LowerShape::Scalar,
                        "reverse" | "reversed" => args
                            .first()
                            .map(|a| self.infer_shape(&a.value.node, shapes, comp))
                            .unwrap_or_else(|| LowerShape::List(Box::new(LowerShape::Scalar), None)),
                        "xor_bytes" => LowerShape::List(Box::new(LowerShape::Scalar), None),
                        "rotl" | "rotr" | "xor" => args
                            .first()
                            .map(|a| self.infer_shape(&a.value.node, shapes, comp))
                            .unwrap_or(LowerShape::Scalar),
                        _ => self
                            .helpers
                            .get(name)
                            .map(|h| h.ret_shape.clone())
                            .unwrap_or(LowerShape::Scalar),
                    }
                } else {
                    LowerShape::Scalar
                }
            }
            Expr::IfExpr { then_expr, .. } => self.infer_shape(&then_expr.node, shapes, comp),
            _ => LowerShape::Scalar,
        }
    }

    pub(super) fn lower_ring_expr(
        &mut self,
        expr: &Expr,
        q: u64,
        env: &BTreeMap<String, CExpr>,
        shapes: &BTreeMap<String, LowerShape>,
        comp: &mut Option<CompState>,
    ) -> Result<CExpr, String> {
        match expr {
            Expr::Binary { op: BinOp::Mod, lhs, rhs }
                if eval_const_u128(&rhs.node) == Some(q as u128) =>
            {
                self.lower_ring_expr(&lhs.node, q, env, shapes, comp)
            }
            Expr::Binary { op: BinOp::Add, lhs, rhs } => {
                if eval_const_u128(&rhs.node) == Some(q as u128) {
                    return self.lower_ring_expr(&lhs.node, q, env, shapes, comp);
                }
                if eval_const_u128(&lhs.node) == Some(q as u128) {
                    return self.lower_ring_expr(&rhs.node, q, env, shapes, comp);
                }
                let l = self.lower_ring_expr(&lhs.node, q, env, shapes, comp)?;
                let r = self.lower_ring_expr(&rhs.node, q, env, shapes, comp)?;
                let (sa, sb) = sort_pair(strip_mod_q(l, q), strip_mod_q(r, q));
                Ok(CExpr::ModAdd(Box::new(sa), Box::new(sb), q))
            }
            Expr::Binary { op: BinOp::Sub, lhs, rhs } => {
                let l = self.lower_ring_expr(&lhs.node, q, env, shapes, comp)?;
                let r = self.lower_ring_expr(&rhs.node, q, env, shapes, comp)?;
                Ok(CExpr::ModSub(
                    Box::new(strip_mod_q(l, q)),
                    Box::new(strip_mod_q(r, q)),
                    q,
                ))
            }
            Expr::Binary { op: BinOp::Mul, lhs, rhs } => {
                // R5-PRV-02: Preserve `% q` on ring multiplication!
                let l = self.lower_ring_expr(&lhs.node, q, env, shapes, comp)?;
                let r = self.lower_ring_expr(&rhs.node, q, env, shapes, comp)?;
                Ok(CExpr::Mod(
                    Box::new(CExpr::Mul(
                        Box::new(strip_mod_q(l, q)),
                        Box::new(strip_mod_q(r, q)),
                    )),
                    Box::new(CExpr::NatLit(q)),
                ))
            }
            _ => {
                // R5-PRV-02: Never drop `% q` on arbitrary expressions inside a ring context!
                let inner = self.lower_expr(expr, env, shapes, comp)?;
                Ok(CExpr::Mod(Box::new(inner), Box::new(CExpr::NatLit(q))))
            }
        }
    }

    pub(super) fn lower_expr(
        &mut self,
        expr: &Expr,
        env: &BTreeMap<String, CExpr>,
        shapes: &BTreeMap<String, LowerShape>,
        comp: &mut Option<CompState>,
    ) -> Result<CExpr, String> {
        self.depth += 1;
        if self.depth > 128 {
            self.depth -= 1;
            return Err("expression lowering recursion depth exceeded".to_string());
        }
        let res = self.lower_expr_inner(expr, env, shapes, comp);
        self.depth -= 1;
        res
    }
}
