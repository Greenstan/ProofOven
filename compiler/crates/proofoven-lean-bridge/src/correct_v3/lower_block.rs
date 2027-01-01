//! Statement-block lowering (`Lowerer::lower_block`) for `CoreV3Correct`.

use super::shapes::{CompState, LowerShape, Lowerer};
use proofoven_certcheck::core_v3_correct::CExpr;
use proofoven_syntax::{Pattern, Spanned, Stmt};
use std::collections::BTreeMap;

impl Lowerer {
    pub(super) fn lower_block(
        &mut self,
        stmts: &[Spanned<Stmt>],
        env: BTreeMap<String, CExpr>,
        shapes: BTreeMap<String, LowerShape>,
        pre: &mut Option<CExpr>,
        _comp: &mut Option<CompState>,
    ) -> Result<CExpr, String> {
        let Some((first, rest)) = stmts.split_first() else {
            return Err("function body has no return expression".to_string());
        };
        match &first.node {
            Stmt::Return(Some(e)) => {
                if !rest.is_empty() {
                    return Err("early return followed by trailing statements unsupported in Core correctness".to_string());
                }
                self.lower_expr(&e.node, &env, &shapes, &mut None)
            }
            Stmt::Return(None) => Err("return without expression unsupported".to_string()),
            Stmt::Assign {
                pattern: Pattern::Ident(name),
                value,
                ..
            } => {
                let v = self.lower_expr(&value.node, &env, &shapes, &mut None)?;
                let vshape = self.infer_shape(&value.node, &shapes, None);
                let mut env2 = env.clone();
                env2.insert(name.clone(), v);
                let mut shapes2 = shapes.clone();
                shapes2.insert(name.clone(), vshape);
                let mut no_comp = None;
                self.lower_block(rest, env2, shapes2, pre, &mut no_comp)
            }
            Stmt::Assign {
                pattern: Pattern::Tuple(ps),
                value,
                ..
            } if ps.len() == 2 => {
                let Pattern::Ident(a) = &ps[0] else {
                    return Err("destructuring assignment unsupported".to_string());
                };
                let Pattern::Ident(b) = &ps[1] else {
                    return Err("destructuring assignment unsupported".to_string());
                };
                let v = self.lower_expr(&value.node, &env, &shapes, &mut None)?;
                let vshape = self.infer_shape(&value.node, &shapes, None);
                let (va, vb) = match v {
                    CExpr::Pair(va, vb) => (*va, *vb),
                    other => (
                        CExpr::Fst(Box::new(other.clone())),
                        CExpr::Snd(Box::new(other)),
                    ),
                };
                let (sha, shb) = match vshape {
                    LowerShape::Pair(sa, sb) => (*sa, *sb),
                    _ => (LowerShape::Scalar, LowerShape::Scalar),
                };
                let mut env2 = env.clone();
                env2.insert(a.clone(), va);
                env2.insert(b.clone(), vb);
                let mut shapes2 = shapes.clone();
                shapes2.insert(a.clone(), sha);
                shapes2.insert(b.clone(), shb);
                let mut no_comp = None;
                self.lower_block(rest, env2, shapes2, pre, &mut no_comp)
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                let c = self.lower_expr(&cond.node, &env, &shapes, &mut None)?;
                *pre = Some(match pre.take() {
                    None => c,
                    Some(p) => CExpr::BAnd(Box::new(p), Box::new(c)),
                });
                let mut no_comp = None;
                self.lower_block(rest, env, shapes, pre, &mut no_comp)
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                // AUD-COR-38 / DEEP-KRN-09: Reject trailing statements after `if` so they are never silently dropped!
                if !rest.is_empty() {
                    return Err("if statement followed by trailing statements unsupported in Core correctness".to_string());
                }
                let c = self.lower_expr(&cond.node, &env, &shapes, &mut None)?;
                let mut pre_t_local: Option<CExpr> = None;
                let mut no_comp = None;
                let t = self.lower_block(then_branch, env.clone(), shapes.clone(), &mut pre_t_local, &mut no_comp)?;
                let Some(eb) = else_branch else {
                    return Err("if without else unsupported in Core correctness".to_string());
                };
                let mut pre_e_local: Option<CExpr> = None;
                let e = self.lower_block(eb, env.clone(), shapes, &mut pre_e_local, &mut no_comp)?;
                // AUD-KRN-06 / DEEP-KRN-11: Propagate branch preconditions into `*pre`!
                if pre_t_local.is_some() || pre_e_local.is_some() {
                    let branch_pre = CExpr::Ite(
                        Box::new(c.clone()),
                        Box::new(pre_t_local.unwrap_or(CExpr::BoolLit(true))),
                        Box::new(pre_e_local.unwrap_or(CExpr::BoolLit(true))),
                    );
                    *pre = Some(match pre.take() {
                        None => branch_pre,
                        Some(p) => CExpr::BAnd(Box::new(p), Box::new(branch_pre)),
                    });
                }
                Ok(CExpr::Ite(Box::new(c), Box::new(t), Box::new(e)))
            }
            Stmt::Expr(e) => {
                // DEEP-KRN-09: Bare expression statement followed by trailing statements MUST NOT drop rest!
                if !rest.is_empty() {
                    return Err("bare expression statement followed by trailing statements unsupported in Core correctness".to_string());
                }
                self.lower_expr(&e.node, &env, &shapes, &mut None)
            }
            _ => Err(format!("unsupported statement in Core correctness: {:?}", first.node)),
        }
    }
}
