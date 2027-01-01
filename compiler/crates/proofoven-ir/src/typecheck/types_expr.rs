use proofoven_syntax::*;
use std::collections::BTreeMap;

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::callee_base_name;
use crate::type_canon::{CanonType, FnSig, TypeAliasTable, canonicalize_type, comparison_rule, eval_const_u128, types_compatible};

use super::inverse_sig::inverse_sig_span_key;
use super::types_ops_calls::{check_binary_op, check_call_arity, infer_builtin_call_ret};
use super::types_stmt::{bind_pattern_type, check_stmts_types, infer_sampled_domain_type};

pub(super) fn check_and_infer_expr(
    expr: &Expr,
    span: Span,
    env: &BTreeMap<String, CanonType>,
    aliases: &TypeAliasTable,
    sigs: &BTreeMap<String, FnSig>,
    diags: &mut Vec<DiagnosticEnvelope>,
) -> CanonType {
    match expr {
        Expr::Int(_) | Expr::BigInt(_) => CanonType::Int,
        Expr::Float(_) => CanonType::Float,
        Expr::Bool(_) => CanonType::Bool,
        Expr::Str(_) => CanonType::Str,
        Expr::Bits { width, .. } => CanonType::Bits(width.map(|w| w as u64)),
        Expr::HexBytes(_) => CanonType::Bytes,
        Expr::Ident(name) => env.get(name).cloned().unwrap_or(CanonType::Any),
        Expr::Unary { op, expr: inner } => {
            let inner_ty =
                check_and_infer_expr(&inner.node, inner.span, env, aliases, sigs, diags);
            match op {
                UnaryOp::Not => {
                    if inner_ty.is_concrete_non_bool() {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_TYPE_MISMATCH",
                                OvenVerdict::Raw,
                                span,
                                format!("logical `not` requires `Bool`, got `{inner_ty}`"),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError)
                            .with_repair("Apply `not` only to boolean expressions."),
                        );
                    }
                    CanonType::Bool
                }
                UnaryOp::Neg => {
                    if matches!(inner_ty, CanonType::Bool | CanonType::Str) {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_TYPE_MISMATCH",
                                OvenVerdict::Raw,
                                span,
                                format!("unary `-` cannot be applied to `{inner_ty}`"),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError)
                            .with_repair("Apply unary `-` only to numeric operands."),
                        );
                    }
                    inner_ty
                }
                UnaryOp::BitNot => {
                    if matches!(inner_ty, CanonType::Str) {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_TYPE_MISMATCH",
                                OvenVerdict::Raw,
                                span,
                                format!("bitwise `~` cannot be applied to `{inner_ty}`"),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError),
                        );
                    }
                    inner_ty
                }
                UnaryOp::Inv => {
                    if let Some(sig) = sigs.get(&inverse_sig_span_key(span)) {
                        return CanonType::Fn(
                            sig.params.iter().map(|(_, t, _)| t.clone()).collect(),
                            Box::new(sig.ret.clone()),
                        );
                    }
                    if matches!(inner_ty, CanonType::Bool | CanonType::Str) {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_TYPE_MISMATCH",
                                OvenVerdict::Raw,
                                span,
                                format!("postfix `^-1` cannot be applied to `{inner_ty}`"),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError)
                            .with_repair("Apply `^-1` only to invertible algebraic values or functions."),
                        );
                    }
                    inner_ty
                }
            }
        }
        Expr::Binary { op, lhs, rhs } => {
            let l_ty = check_and_infer_expr(&lhs.node, lhs.span, env, aliases, sigs, diags);
            let r_ty = check_and_infer_expr(&rhs.node, rhs.span, env, aliases, sigs, diags);
            if let Some((message, repair)) =
                comparison_rule(*op, &l_ty, &r_ty, &lhs.node, &rhs.node)
            {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        message,
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(repair),
                );
            }
            check_binary_op(*op, span, &l_ty, &r_ty, diags)
        }
        Expr::Call {
            callee,
            using,
            args,
        } => {
            let _ = check_and_infer_expr(&callee.node, callee.span, env, aliases, sigs, diags);
            for (_, v) in using {
                let _ = check_and_infer_expr(&v.node, v.span, env, aliases, sigs, diags);
            }
            for a in args {
                let _ = check_and_infer_expr(&a.value.node, a.value.span, env, aliases, sigs, diags);
            }

            // Static arity/return check for statically resolved inverse callees.
            if let Some(sig) = sigs.get(&inverse_sig_span_key(callee.span)) {
                check_call_arity("inverse function", sig, args, span, diags);
                return sig.ret.clone();
            }

            // Static arity check for calls to locally declared `TopDecl::Fn` not shadowed by a local var.
            if let Expr::Ident(fname) = &callee.node {
                if !env.contains_key(fname) {
                    if let Some(sig) = sigs.get(fname) {
                        check_call_arity(fname, sig, args, span, diags);
                        return sig.ret.clone();
                    }
                } else if let Some(CanonType::Fn(_, ret)) = env.get(fname) {
                    return (**ret).clone();
                }
            }

            if callee_base_name(&callee.node) == Some("bits") {
                let w = args
                    .get(1)
                    .and_then(|a| eval_const_u128(&a.value.node))
                    .and_then(|v| u64::try_from(v).ok());
                return CanonType::Bits(w);
            }
            infer_builtin_call_ret(&callee.node)
        }
        Expr::Field { base, .. } => {
            let _ = check_and_infer_expr(&base.node, base.span, env, aliases, sigs, diags);
            CanonType::Any
        }
        Expr::Index { base, index } => {
            let b_ty = check_and_infer_expr(&base.node, base.span, env, aliases, sigs, diags);
            let _ = check_and_infer_expr(&index.node, index.span, env, aliases, sigs, diags);
            match b_ty {
                CanonType::Array(elem, _) => *elem,
                CanonType::Bytes => CanonType::Byte,
                CanonType::Map(_, v) => *v,
                _ => CanonType::Any,
            }
        }
        Expr::Slice { base, start, end } => {
            let b_ty = check_and_infer_expr(&base.node, base.span, env, aliases, sigs, diags);
            if let Some(s) = start {
                let _ = check_and_infer_expr(&s.node, s.span, env, aliases, sigs, diags);
            }
            if let Some(e) = end {
                let _ = check_and_infer_expr(&e.node, e.span, env, aliases, sigs, diags);
            }
            match b_ty {
                CanonType::Array(elem, _) => CanonType::Array(elem, None),
                CanonType::Bytes => CanonType::Bytes,
                CanonType::Str => CanonType::Str,
                _ => CanonType::Any,
            }
        }
        Expr::Range { start, end, .. } => {
            let _ = check_and_infer_expr(&start.node, start.span, env, aliases, sigs, diags);
            let _ = check_and_infer_expr(&end.node, end.span, env, aliases, sigs, diags);
            CanonType::Array(Box::new(CanonType::Int), None)
        }
        Expr::Tuple(xs) => {
            if xs.is_empty() {
                CanonType::Unit
            } else {
                let elem_tys = xs
                    .iter()
                    .map(|x| check_and_infer_expr(&x.node, x.span, env, aliases, sigs, diags))
                    .collect();
                CanonType::Tuple(elem_tys)
            }
        }
        Expr::List(xs) => {
            if xs.is_empty() {
                CanonType::Array(Box::new(CanonType::Any), None)
            } else {
                let mut elem_ty: Option<CanonType> = None;
                for x in xs {
                    let t = check_and_infer_expr(&x.node, x.span, env, aliases, sigs, diags);
                    elem_ty = match elem_ty {
                        None => Some(t),
                        Some(prev) if prev == t => Some(prev),
                        Some(prev) if types_compatible(&prev, &t) => Some(prev),
                        Some(_) => Some(CanonType::Any),
                    };
                }
                CanonType::Array(
                    Box::new(elem_ty.unwrap_or(CanonType::Any)),
                    Some(xs.len() as u64),
                )
            }
        }
        Expr::Set(xs) => {
            let mut elem_ty = CanonType::Any;
            for (i, x) in xs.iter().enumerate() {
                let t = check_and_infer_expr(&x.node, x.span, env, aliases, sigs, diags);
                if i == 0 {
                    elem_ty = t;
                } else if elem_ty != t {
                    elem_ty = CanonType::Any;
                }
            }
            CanonType::Set(Box::new(elem_ty))
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                if !matches!(k.node, Expr::Ident(_)) {
                    let _ = check_and_infer_expr(&k.node, k.span, env, aliases, sigs, diags);
                }
                let _ = check_and_infer_expr(&v.node, v.span, env, aliases, sigs, diags);
            }
            CanonType::Map(Box::new(CanonType::Any), Box::new(CanonType::Any))
        }
        Expr::ListComp {
            elem,
            var,
            iter,
            filter,
        } => {
            let iter_ty = check_and_infer_expr(&iter.node, iter.span, env, aliases, sigs, diags);
            let mut inner = env.clone();
            let item_ty = match iter_ty {
                CanonType::Array(e, _) | CanonType::Set(e) => *e,
                CanonType::Bytes => CanonType::Byte,
                _ => CanonType::Any,
            };
            bind_pattern_type(var, item_ty, &mut inner);
            if let Some(f) = filter {
                let f_ty = check_and_infer_expr(&f.node, f.span, &inner, aliases, sigs, diags);
                if f_ty.is_concrete_non_bool() {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_MISMATCH",
                            OvenVerdict::Raw,
                            f.span,
                            format!("comprehension filter must be `Bool`, got `{f_ty}`"),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError),
                    );
                }
            }
            let e_ty = check_and_infer_expr(&elem.node, elem.span, &inner, aliases, sigs, diags);
            CanonType::Array(Box::new(e_ty), None)
        }
        Expr::SetComp {
            elem,
            var,
            iter,
            filter,
        } => {
            let iter_ty = check_and_infer_expr(&iter.node, iter.span, env, aliases, sigs, diags);
            let mut inner = env.clone();
            let item_ty = match iter_ty {
                CanonType::Array(e, _) | CanonType::Set(e) => *e,
                CanonType::Bytes => CanonType::Byte,
                _ => CanonType::Any,
            };
            bind_pattern_type(var, item_ty, &mut inner);
            if let Some(f) = filter {
                let f_ty = check_and_infer_expr(&f.node, f.span, &inner, aliases, sigs, diags);
                if f_ty.is_concrete_non_bool() {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_MISMATCH",
                            OvenVerdict::Raw,
                            f.span,
                            format!("set comprehension filter must be `Bool`, got `{f_ty}`"),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError),
                    );
                }
            }
            let e_ty = check_and_infer_expr(&elem.node, elem.span, &inner, aliases, sigs, diags);
            CanonType::Set(Box::new(e_ty))
        }
        Expr::Lambda { params, body } => {
            let mut inner = env.clone();
            let mut p_tys = Vec::with_capacity(params.len());
            for p in params {
                let t = p
                    .ty
                    .as_ref()
                    .map(|te| canonicalize_type(te, aliases))
                    .unwrap_or(CanonType::Any);
                inner.insert(p.name.clone(), t.clone());
                p_tys.push(t);
            }
            let ret_ty = match body {
                LambdaBody::Expr(e) => {
                    check_and_infer_expr(&e.node, e.span, &inner, aliases, sigs, diags)
                }
                LambdaBody::Block(stmts) => {
                    check_stmts_types(stmts, &mut inner, aliases, sigs, None, None, diags);
                    CanonType::Any
                }
            };
            CanonType::Fn(p_tys, Box::new(ret_ty))
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            let cond_ty = check_and_infer_expr(&cond.node, cond.span, env, aliases, sigs, diags);
            if cond_ty.is_concrete_non_bool() {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        cond.span,
                        format!("`if` expression condition must be `Bool`, got `{cond_ty}`"),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError),
                );
            }
            let t_ty =
                check_and_infer_expr(&then_expr.node, then_expr.span, env, aliases, sigs, diags);
            let e_ty =
                check_and_infer_expr(&else_expr.node, else_expr.span, env, aliases, sigs, diags);
            if t_ty == e_ty {
                t_ty
            } else if matches!(t_ty, CanonType::Any) {
                e_ty
            } else if matches!(e_ty, CanonType::Any) {
                t_ty
            } else {
                CanonType::Any
            }
        }
        Expr::InlineSample(inner) => {
            let _ = check_and_infer_expr(&inner.node, inner.span, env, aliases, sigs, diags);
            infer_sampled_domain_type(&inner.node, aliases)
        }
        Expr::Card(inner) => {
            let _ = check_and_infer_expr(&inner.node, inner.span, env, aliases, sigs, diags);
            CanonType::Nat
        }
        Expr::Prob(inner) => {
            let _ = check_and_infer_expr(&inner.node, inner.span, env, aliases, sigs, diags);
            CanonType::Float
        }
        Expr::Realizes { .. } | Expr::Indiff { .. } => CanonType::Bool,
    }
}

