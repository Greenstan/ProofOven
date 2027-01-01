//! Expression lowering dispatch (`Lowerer::lower_expr_inner`) for `CoreV3Correct`.

use super::normalize::normalize_mod;
use super::shapes::{CompState, LowerShape, Lowerer};
use proofoven_certcheck::core_v3_correct::CExpr;
use proofoven_ir::type_canon::eval_const_u128;
use proofoven_syntax::{BinOp, Expr, Pattern, UnaryOp};
use std::collections::BTreeMap;

impl Lowerer {
    pub(super) fn lower_expr_inner(
        &mut self,
        expr: &Expr,
        env: &BTreeMap<String, CExpr>,
        shapes: &BTreeMap<String, LowerShape>,
        comp: &mut Option<CompState>,
    ) -> Result<CExpr, String> {
        match expr {
            Expr::Int(n) => {
                if *n < 0 {
                    return Err(format!("negative integer literal {n} unsupported"));
                }
                Ok(CExpr::NatLit(*n as u64))
            }
            Expr::BigInt(raw) => {
                let cleaned: String = raw.chars().filter(|c| *c != '_').collect();
                let n = if let Some(h) = cleaned.strip_prefix("0x").or_else(|| cleaned.strip_prefix("0X")) {
                    u64::from_str_radix(h, 16)
                } else if let Some(b) = cleaned.strip_prefix("0b").or_else(|| cleaned.strip_prefix("0B")) {
                    u64::from_str_radix(b, 2)
                } else {
                    cleaned.parse::<u64>()
                }
                .map_err(|e| format!("unsupported BigInt literal `{raw}`: {e}"))?;
                Ok(CExpr::NatLit(n))
            }
            Expr::Bool(b) => Ok(CExpr::BoolLit(*b)),
            Expr::Bits { raw, width: _ } => {
                let cleaned = raw.replace('_', "");
                let n = if let Some(h) = cleaned.strip_prefix("0x").or_else(|| cleaned.strip_prefix("0X")) {
                    u64::from_str_radix(h, 16)
                } else {
                    cleaned.parse::<u64>()
                }
                .map_err(|e| format!("unsupported Bits literal `{raw}`: {e}"))?;
                Ok(CExpr::NatLit(n))
            }
            Expr::HexBytes(bs) => {
                let mut out = CExpr::ListNil;
                for b in bs.iter().rev() {
                    out = CExpr::ListCons(Box::new(CExpr::NatLit(*b as u64)), Box::new(out));
                }
                Ok(out)
            }
            Expr::Ident(name) => env
                .get(name)
                .cloned()
                .ok_or_else(|| format!("unknown identifier `{name}` in Core correctness lowering")),
            Expr::Unary { op, expr } => match op {
                UnaryOp::Not => Ok(CExpr::BNot(Box::new(self.lower_expr(&expr.node, env, shapes, comp)?))),
                _ => Err(format!("unsupported unary op {op:?}")),
            },
            Expr::Binary { op, lhs, rhs } => {
                if matches!(op, BinOp::Mod) {
                    if let Some(q) = eval_const_u128(&rhs.node)
                        && q > 0
                        && q <= u64::MAX as u128
                    {
                        let lshape = self.infer_shape(&lhs.node, shapes, comp.as_ref());
                        if lshape.ring_mod() == Some(q as u64) {
                            return self.lower_ring_expr(&lhs.node, q as u64, env, shapes, comp);
                        }
                        let l = self.lower_expr(&lhs.node, env, shapes, comp)?;
                        let _r = self.lower_expr(&rhs.node, env, shapes, comp)?;
                        return Ok(normalize_mod(l, q as u64));
                    }
                }
                if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
                    let ls = self.infer_shape(&lhs.node, shapes, comp.as_ref());
                    let rs = self.infer_shape(&rhs.node, shapes, comp.as_ref());
                    // RT3-1-3: Only lower unreduced `+`/`-`/`*` to ring arithmetic when BOTH
                    // operands have the SAME genuine `LowerShape::Ring(q)` (from declared `Z_q`/`F_q`
                    // types, never from `% q`) AND the enclosing return context expects `Ring(q)`.
                    if let (Some(lq), Some(rq)) = (ls.ring_mod(), rs.ring_mod())
                        && lq == rq
                        && self.expected_ret_ring == Some(lq)
                    {
                        return self.lower_ring_expr(expr, lq, env, shapes, comp);
                    }
                }
                if matches!(op, BinOp::Xor) {
                    let ls = self.infer_shape(&lhs.node, shapes, comp.as_ref());
                    let rs = self.infer_shape(&rhs.node, shapes, comp.as_ref());
                    if ls.is_list() || rs.is_list() {
                        let l = self.lower_expr(&lhs.node, env, shapes, comp)?;
                        let r = self.lower_expr(&rhs.node, env, shapes, comp)?;
                        let va = self.fresh_binder("x", env);
                        self.bound_c_vars.insert(va.clone());
                        let vb = self.fresh_binder("y", env);
                        self.bound_c_vars.remove(&va);
                        return Ok(CExpr::ZipMap {
                            var_a: va.clone(),
                            var_b: vb.clone(),
                            list_a: Box::new(l),
                            list_b: Box::new(r),
                            body: Box::new(CExpr::Xor(
                                Box::new(CExpr::Var(va)),
                                Box::new(CExpr::Var(vb)),
                            )),
                        });
                    }
                }
                if matches!(op, BinOp::RotL | BinOp::RotR) {
                    // DEEP-KRN-10: Lower scalar bit rotation using true fixed-width
                    // `(x << k) | (x >> (w - k))` masked to `w` bits (NEVER plain `Shl`/`Shr`),
                    // and fail closed if the operand bit width is unknown or outside `1..=64`.
                    let ls = self.infer_shape(&lhs.node, shapes, comp.as_ref());
                    let Some(w) = ls.bit_width().filter(|&w| (1..=64).contains(&w)) else {
                        return Err(format!(
                            "scalar bit rotation `{op:?}` requires fixed bit-width operand Bits(1..=64)"
                        ));
                    };
                    let l = self.lower_expr(&lhs.node, env, shapes, comp)?;
                    let mask = if w == 64 { u64::MAX } else { (1u64 << w) - 1 };
                    let w_u64 = w as u64;
                    let masked_l = CExpr::BitAnd(Box::new(l), Box::new(CExpr::NatLit(mask)));
                    if let Some(c) = eval_const_u128(&rhs.node) {
                        let s = (c % (w as u128)) as u64;
                        if s == 0 {
                            return Ok(masked_l);
                        }
                        let inv_s = w_u64 - s;
                        return if matches!(op, BinOp::RotL) {
                            Ok(CExpr::BitOr(
                                Box::new(CExpr::BitAnd(
                                    Box::new(CExpr::Shl(
                                        Box::new(masked_l.clone()),
                                        Box::new(CExpr::NatLit(s)),
                                    )),
                                    Box::new(CExpr::NatLit(mask)),
                                )),
                                Box::new(CExpr::Shr(
                                    Box::new(masked_l),
                                    Box::new(CExpr::NatLit(inv_s)),
                                )),
                            ))
                        } else {
                            Ok(CExpr::BitOr(
                                Box::new(CExpr::Shr(
                                    Box::new(masked_l.clone()),
                                    Box::new(CExpr::NatLit(s)),
                                )),
                                Box::new(CExpr::BitAnd(
                                    Box::new(CExpr::Shl(
                                        Box::new(masked_l),
                                        Box::new(CExpr::NatLit(inv_s)),
                                    )),
                                    Box::new(CExpr::NatLit(mask)),
                                )),
                            ))
                        };
                    }
                    let r = self.lower_expr(&rhs.node, env, shapes, comp)?;
                    let rmod = CExpr::Mod(Box::new(r), Box::new(CExpr::NatLit(w_u64)));
                    let inv_r = CExpr::Sub(Box::new(CExpr::NatLit(w_u64)), Box::new(rmod.clone()));
                    let rotated = if matches!(op, BinOp::RotL) {
                        CExpr::BitOr(
                            Box::new(CExpr::BitAnd(
                                Box::new(CExpr::Shl(
                                    Box::new(masked_l.clone()),
                                    Box::new(rmod.clone()),
                                )),
                                Box::new(CExpr::NatLit(mask)),
                            )),
                            Box::new(CExpr::Shr(Box::new(masked_l.clone()), Box::new(inv_r))),
                        )
                    } else {
                        CExpr::BitOr(
                            Box::new(CExpr::Shr(
                                Box::new(masked_l.clone()),
                                Box::new(rmod.clone()),
                            )),
                            Box::new(CExpr::BitAnd(
                                Box::new(CExpr::Shl(Box::new(masked_l.clone()), Box::new(inv_r))),
                                Box::new(CExpr::NatLit(mask)),
                            )),
                        )
                    };
                    return Ok(CExpr::Ite(
                        Box::new(CExpr::Eq(Box::new(rmod), Box::new(CExpr::NatLit(0)))),
                        Box::new(masked_l),
                        Box::new(rotated),
                    ));
                }
                let l = self.lower_expr(&lhs.node, env, shapes, comp)?;
                let r = self.lower_expr(&rhs.node, env, shapes, comp)?;
                match op {
                    BinOp::Add => Ok(CExpr::Add(Box::new(l), Box::new(r))),
                    BinOp::Sub => Ok(CExpr::Sub(Box::new(l), Box::new(r))),
                    BinOp::Mul => Ok(CExpr::Mul(Box::new(l), Box::new(r))),
                    BinOp::Mod => Ok(CExpr::Mod(Box::new(l), Box::new(r))),
                    BinOp::Xor => Ok(CExpr::Xor(Box::new(l), Box::new(r))),
                    BinOp::BitAnd => Ok(CExpr::BitAnd(Box::new(l), Box::new(r))),
                    BinOp::BitOr => Ok(CExpr::BitOr(Box::new(l), Box::new(r))),
                    BinOp::Shl => Ok(CExpr::Shl(Box::new(l), Box::new(r))),
                    BinOp::Shr => Ok(CExpr::Shr(Box::new(l), Box::new(r))),
                    BinOp::Eq => Ok(CExpr::Eq(Box::new(l), Box::new(r))),
                    BinOp::Ne => Ok(CExpr::BNot(Box::new(CExpr::Eq(Box::new(l), Box::new(r))))),
                    BinOp::Lt => Ok(CExpr::Lt(Box::new(l), Box::new(r))),
                    BinOp::Le => Ok(CExpr::Le(Box::new(l), Box::new(r))),
                    BinOp::Gt => Ok(CExpr::Lt(Box::new(r), Box::new(l))),
                    BinOp::Ge => Ok(CExpr::Le(Box::new(r), Box::new(l))),
                    BinOp::And => Ok(CExpr::BAnd(Box::new(l), Box::new(r))),
                    BinOp::Or => Ok(CExpr::BOr(Box::new(l), Box::new(r))),
                    _ => Err(format!("unsupported binary op {op:?}")),
                }
            }
            Expr::Card(inner) => Ok(CExpr::Len(Box::new(
                self.lower_expr(&inner.node, env, shapes, comp)?,
            ))),
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => Ok(CExpr::Ite(
                Box::new(self.lower_expr(&cond.node, env, shapes, comp)?),
                Box::new(self.lower_expr(&then_expr.node, env, shapes, comp)?),
                Box::new(self.lower_expr(&else_expr.node, env, shapes, comp)?),
            )),
            Expr::Tuple(xs) => match xs.as_slice() {
                [one] => self.lower_expr(&one.node, env, shapes, comp),
                [a, b] => Ok(CExpr::Pair(
                    Box::new(self.lower_expr(&a.node, env, shapes, comp)?),
                    Box::new(self.lower_expr(&b.node, env, shapes, comp)?),
                )),
                _ => Err("tuples with arity != 2 unsupported in Core correctness".to_string()),
            },
            Expr::List(xs) => {
                let mut out = CExpr::ListNil;
                for x in xs.iter().rev() {
                    out = CExpr::ListCons(
                        Box::new(self.lower_expr(&x.node, env, shapes, comp)?),
                        Box::new(out),
                    );
                }
                Ok(out)
            }
            Expr::Index { base, index } => {
                if let Some(cs) = comp.as_mut()
                    && let (Expr::Ident(b), Expr::Ident(idx)) = (&base.node, &index.node)
                    && *idx == cs.bound_var
                {
                    if *b == cs.msg_src {
                        cs.used_msg = true;
                        return Ok(CExpr::Var(cs.msg_binder.clone()));
                    }
                    if *b == cs.key_src {
                        cs.used_key = true;
                        return Ok(CExpr::Var(cs.key_binder.clone()));
                    }
                }
                Ok(CExpr::Index(
                    Box::new(self.lower_expr(&base.node, env, shapes, comp)?),
                    Box::new(self.lower_expr(&index.node, env, shapes, comp)?),
                ))
            }
            Expr::ListComp {
                elem,
                var,
                iter,
                filter,
            } => {
                if filter.is_some() {
                    return Err("filtered list comprehensions unsupported in Core correctness".to_string());
                }
                let bound_name = match var {
                    Pattern::Ident(s) => s.clone(),
                    _ => return Err("destructuring list-comprehension binder unsupported".to_string()),
                };
                if let Expr::Ident(iter_name) = &iter.node {
                    let list_expr = env
                        .get(iter_name)
                        .cloned()
                        .ok_or_else(|| format!("unknown comprehension iterable `{iter_name}`"))?;
                    let elem_shape = match shapes.get(iter_name) {
                        Some(LowerShape::List(inner, _)) => (**inner).clone(),
                        _ => LowerShape::Scalar,
                    };
                    // AUD-COR-40: Avoid capturing outer comprehension binder `x`.
                    let binder = self.fresh_binder("x", env);
                    let mut env2 = env.clone();
                    env2.insert(bound_name.clone(), CExpr::Var(binder.clone()));
                    let mut shapes2 = shapes.clone();
                    shapes2.insert(bound_name.clone(), elem_shape);
                    let mut no_comp = None;
                    self.bound_c_vars.insert(binder.clone());
                    let body = self.lower_expr(&elem.node, &env2, &shapes2, &mut no_comp);
                    self.bound_c_vars.remove(&binder);
                    let body = body?;
                    return Ok(CExpr::MapList {
                        var: binder,
                        list: Box::new(list_expr),
                        body: Box::new(body),
                    });
                }
                if let Expr::Range {
                    start,
                    end,
                    inclusive: false,
                } = &iter.node
                    && matches!(start.node, Expr::Int(0))
                {
                    let base_src = match &end.node {
                        Expr::Card(inner) => match &inner.node {
                            Expr::Ident(s) => Some(s.clone()),
                            _ => None,
                        },
                        Expr::Call { callee, args, .. } => {
                            if let Expr::Ident(name) = &callee.node
                                && name == "len"
                                && args.len() == 1
                                && let Expr::Ident(s) = &args[0].value.node
                            {
                                Some(s.clone())
                            } else {
                                None
                            }
                        }
                        _ => None,
                    };
                    if let Some(base) = base_src
                        && let Some(msg_var) = env.get(&base).cloned()
                    {
                        let key_src = self.key_src.clone().unwrap_or_default();
                        let idx_binder = self.fresh_binder("i", env);
                        self.bound_c_vars.insert(idx_binder.clone());
                        let msg_binder = self.fresh_binder("x", env);
                        self.bound_c_vars.insert(msg_binder.clone());
                        let key_binder = self.fresh_binder("y", env);
                        self.bound_c_vars.insert(key_binder.clone());
                        let mut cs = CompState {
                            bound_var: bound_name.clone(),
                            msg_src: base.clone(),
                            key_src,
                            msg_binder: msg_binder.clone(),
                            key_binder: key_binder.clone(),
                            used_msg: false,
                            used_key: false,
                        };
                        let mut env2 = env.clone();
                        env2.insert(bound_name.clone(), CExpr::Var(idx_binder.clone()));
                        let mut shapes2 = shapes.clone();
                        shapes2.insert(bound_name.clone(), LowerShape::Scalar);
                        let mut comp_opt = Some(cs);
                        let body_res = self.lower_expr(&elem.node, &env2, &shapes2, &mut comp_opt);
                        self.bound_c_vars.remove(&key_binder);
                        self.bound_c_vars.remove(&msg_binder);
                        self.bound_c_vars.remove(&idx_binder);
                        let body = body_res?;
                        cs = comp_opt.ok_or_else(|| {
                            "comprehension state unexpectedly missing after lowering body"
                                .to_string()
                        })?;
                        if cs.used_msg && cs.used_key {
                            let key_var = env
                                .get(&cs.key_src)
                                .cloned()
                                .ok_or_else(|| "key variable not found for zip comprehension".to_string())?;
                            return Ok(CExpr::ZipMap {
                                var_a: msg_binder,
                                var_b: key_binder,
                                list_a: Box::new(msg_var),
                                list_b: Box::new(key_var),
                                body: Box::new(body),
                            });
                        }
                        if cs.used_msg {
                            return Ok(CExpr::MapList {
                                var: msg_binder,
                                list: Box::new(msg_var),
                                body: Box::new(body),
                            });
                        }
                        return Ok(CExpr::MapRange {
                            var: idx_binder,
                            bound: Box::new(CExpr::Len(Box::new(msg_var))),
                            body: Box::new(body),
                        });
                    }
                    let endv = self.lower_expr(&end.node, env, shapes, comp)?;
                    let idx_binder = self.fresh_binder("i", env);
                    let mut env2 = env.clone();
                    env2.insert(bound_name.clone(), CExpr::Var(idx_binder.clone()));
                    let mut shapes2 = shapes.clone();
                    shapes2.insert(bound_name, LowerShape::Scalar);
                    let mut no_comp = None;
                    self.bound_c_vars.insert(idx_binder.clone());
                    let body = self.lower_expr(&elem.node, &env2, &shapes2, &mut no_comp);
                    self.bound_c_vars.remove(&idx_binder);
                    let body = body?;
                    return Ok(CExpr::MapRange {
                        var: idx_binder,
                        bound: Box::new(endv),
                        body: Box::new(body),
                    });
                }
                Err("unsupported list-comprehension shape in Core correctness lowering".to_string())
            }
            Expr::Call {
                callee,
                using,
                args,
            } => {
                if !using.is_empty() {
                    return Err("named `using` arguments unsupported".to_string());
                }
                if let Expr::Field { base, field } = &callee.node {
                    if field == "map" && args.len() == 1 && args[0].name.is_none() {
                        let base_shape = self.infer_shape(&base.node, shapes, comp.as_ref());
                        if !base_shape.is_list() {
                            return Err("`.map` receiver must be list-typed in Core correctness lowering".to_string());
                        }
                        let base_c = self.lower_expr(&base.node, env, shapes, comp)?;
                        let table = match &args[0].value.node {
                            Expr::Ident(sname) => self.sbox_tables.get(sname).cloned(),
                            Expr::Unary { op: UnaryOp::Inv, expr: inner } => match &inner.node {
                                Expr::Ident(sname) => self.sbox_inv_tables.get(sname).cloned(),
                                _ => None,
                            },
                            _ => None,
                        }
                        .ok_or_else(|| {
                            "`.map` inverse/forward table not available for derived kernel lowering".to_string()
                        })?;
                        return Ok(CExpr::MapList {
                            var: "x".to_string(),
                            list: Box::new(base_c),
                            body: Box::new(CExpr::Index(
                                Box::new(CExpr::NatList(table)),
                                Box::new(CExpr::Var("x".to_string())),
                            )),
                        });
                    }
                    return Err(format!("method/field call `.{field}` unsupported in Core correctness lowering"));
                }
                let Expr::Ident(name) = &callee.node else {
                    return Err("method/field calls unsupported in Core correctness lowering".to_string());
                };
                match name.as_str() {
                    "bytes" if args.len() == 1 => self.lower_expr(&args[0].value.node, env, shapes, comp),
                    "len" if args.len() == 1 => Ok(CExpr::Len(Box::new(
                        self.lower_expr(&args[0].value.node, env, shapes, comp)?,
                    ))),
                    "reverse" | "reversed" if args.len() == 1 => {
                        // R5-PRV-05: Wire `reverse` / `reversed` to `CExpr::ReverseList`.
                        Ok(CExpr::ReverseList(Box::new(
                            self.lower_expr(&args[0].value.node, env, shapes, comp)?,
                        )))
                    }
                    "xor_bytes" if args.len() == 2 => {
                        let a = self.lower_expr(&args[0].value.node, env, shapes, comp)?;
                        let b = self.lower_expr(&args[1].value.node, env, shapes, comp)?;
                        Ok(CExpr::ZipMap {
                            var_a: "x".to_string(),
                            var_b: "y".to_string(),
                            list_a: Box::new(a),
                            list_b: Box::new(b),
                            body: Box::new(CExpr::Xor(
                                Box::new(CExpr::Var("x".to_string())),
                                Box::new(CExpr::Var("y".to_string())),
                            )),
                        })
                    }
                    "xor" if args.len() == 2 => {
                        let sh = self.infer_shape(&args[0].value.node, shapes, comp.as_ref());
                        let a = self.lower_expr(&args[0].value.node, env, shapes, comp)?;
                        let b = self.lower_expr(&args[1].value.node, env, shapes, comp)?;
                        if sh.is_list() {
                            Ok(CExpr::ZipMap {
                                var_a: "x".to_string(),
                                var_b: "y".to_string(),
                                list_a: Box::new(a),
                                list_b: Box::new(b),
                                body: Box::new(CExpr::Xor(
                                    Box::new(CExpr::Var("x".to_string())),
                                    Box::new(CExpr::Var("y".to_string())),
                                )),
                            })
                        } else {
                            Ok(CExpr::Xor(Box::new(a), Box::new(b)))
                        }
                    }
                    "rotl" | "rotr" if args.len() == 2 => {
                        let sh = self.infer_shape(&args[0].value.node, shapes, comp.as_ref());
                        if !sh.is_list() {
                            return Err(format!("scalar bit rotation `{name}` unsupported in Core correctness lowering"));
                        }
                        let list = self.lower_expr(&args[0].value.node, env, shapes, comp)?;
                        let amount = self.lower_expr(&args[1].value.node, env, shapes, comp)?;
                        Ok(CExpr::RotList {
                            left: name == "rotl",
                            list: Box::new(list),
                            amount: Box::new(amount),
                        })
                    }
                    _ => {
                        let Some(helper) = self.helpers.get(name).cloned() else {
                            return Err(format!("unsupported call `{name}` in Core correctness lowering"));
                        };
                        if args.len() != helper.params.len() {
                            return Err(format!(
                                "helper `{name}` expects {} args, got {}",
                                helper.params.len(),
                                args.len()
                            ));
                        }
                        let mut helper_env = BTreeMap::new();
                        let mut helper_shapes = helper.param_shapes.clone();
                        let bind_x = self.helper_bind_x && !helper.params.is_empty();
                        let mut first_value: Option<(String, CExpr)> = None;
                        let mut lowered_args = Vec::with_capacity(args.len());
                        for a in args {
                            lowered_args.push(self.lower_expr(&a.value.node, env, shapes, comp)?);
                        }
                        // DEEP-KRN-10: Pick a fresh helper binder so nested helper calls
                        // cannot capture an enclosing `"__x"` free in other arguments.
                        let x_binder = if bind_x {
                            let mut arg_env = env.clone();
                            for (i, v) in lowered_args.iter().enumerate() {
                                arg_env.insert(format!("__arg_{i}"), v.clone());
                            }
                            Some(self.fresh_binder("__x", &arg_env))
                        } else {
                            None
                        };
                        for (idx, (p, v)) in helper.params.iter().zip(lowered_args.into_iter()).enumerate() {
                            if let Some(ref xb) = x_binder
                                && idx == 0
                            {
                                helper_env.insert(p.clone(), CExpr::Var(xb.clone()));
                                first_value = Some((xb.clone(), v));
                                // Preserve declared `helper.param_shapes` (e.g. `Bits(64)`)!
                                helper_shapes.entry(p.clone()).or_insert(LowerShape::Scalar);
                            } else {
                                helper_env.insert(p.clone(), v);
                            }
                        }
                        let mut helper_pre: Option<CExpr> = None;
                        let mut no_comp = None;
                        if let Some((ref xb, _)) = first_value {
                            self.bound_c_vars.insert(xb.clone());
                        }
                        let prev_ret_ring = self.expected_ret_ring;
                        self.expected_ret_ring = helper.ret_shape.elem_ring_mod();
                        let body_res = self.lower_block(&helper.body, helper_env, helper_shapes, &mut helper_pre, &mut no_comp);
                        self.expected_ret_ring = prev_ret_ring;
                        if let Some((ref xb, _)) = first_value {
                            self.bound_c_vars.remove(xb);
                        }
                        let body = body_res?;
                        if helper_pre.is_some() {
                            return Err(format!("helper `{name}` has unsupported verify/assert precondition"));
                        }
                        if let Some((xb, v)) = first_value {
                            Ok(CExpr::LetIn {
                                name: xb,
                                value: Box::new(v),
                                body: Box::new(body),
                            })
                        } else {
                            Ok(body)
                        }
                    }
                }
            }
            _ => Err(format!("unsupported expression in Core correctness lowering: {expr:?}")),
        }
    }
}
