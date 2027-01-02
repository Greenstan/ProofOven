use proofoven_syntax::*;
use std::collections::BTreeSet;

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::format_expr;
use crate::types::TypedIr;

use super::imports_and_scope::collect_pattern_bound_names;
use super::schemes_calls_collect::{CallCheckScope, ContainerKind, non_callable_literal_kind};
use super::schemes_calls_walk::{check_calls_in_stmts, check_stdlib_alias_call, check_stdlib_arg_order_call};

pub(super) fn check_calls_in_expr(
    expr: &Expr,
    span: Span,
    scope: &CallCheckScope,
    locals: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match expr {
        Expr::Call { callee, using, args } => {
            check_stdlib_arg_order_call(callee, args, span, scope, locals, diags);
            check_stdlib_alias_call(callee, span, scope, locals, diags);
            if let Some(lit_kind) = non_callable_literal_kind(&callee.node) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_CALL_NON_CALLABLE",
                        OvenVerdict::Raw,
                        span,
                        format!(
                            "cannot call non-callable {lit_kind} literal `{}`",
                            format_expr(&callee.node)
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(
                        "Replace the callee with a declared function, scheme method, closure, or callable builtin.",
                    ),
                );
            } else {
                let container_hit: Option<(ContainerKind, String)> = match &callee.node {
                    Expr::Ident(name) if !locals.contains(name) => {
                        scope.containers.get(name).map(|k| (*k, name.clone()))
                    }
                    Expr::Field { base, field } => match &base.node {
                        Expr::Ident(mod_name) if !locals.contains(mod_name) => scope
                            .module_members
                            .get(mod_name)
                            .and_then(|m| m.get(field))
                            .map(|k| (*k, format!("{mod_name}.{field}"))),
                        _ => None,
                    },
                    _ => None,
                };
                match container_hit {
                    Some((ContainerKind::FunctorScheme { arity }, sname)) => {
                        if args.len() != arity {
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_SCHEME_FUNCTOR_ARITY",
                                    OvenVerdict::Raw,
                                    span,
                                    format!(
                                        "functor scheme `{sname}` expects {arity} scheme argument(s), got {}",
                                        args.len()
                                    ),
                                )
                                .with_cause(BurnCause::SyntaxOrTypeError)
                                .with_repair(format!(
                                    "Pass exactly {arity} scheme argument(s) to `{sname}(...)`."
                                )),
                            );
                        }
                    }
                    Some((ContainerKind::Scheme, sname)) => {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_SCHEME_INSTANTIATION_UNSUPPORTED",
                                OvenVerdict::Raw,
                                span,
                                format!(
                                    "parameterized scheme instantiation `{sname}(...)` is not yet supported"
                                ),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError)
                            .with_repair(format!(
                                "Access `{sname}.<method>(...)` directly using its default parameters, or declare a concrete specialized scheme."
                            )),
                        );
                    }
                    Some((ContainerKind::Module, mname)) => {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_MODULE_INSTANTIATION_UNSUPPORTED",
                                OvenVerdict::Raw,
                                span,
                                format!(
                                    "parameterized module instantiation `{mname}(...)` is not yet supported"
                                ),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError)
                            .with_repair(format!(
                                "Access `{mname}.<member>` directly using its default parameters, or define a concrete module."
                            )),
                        );
                    }
                    Some((ContainerKind::Sketch, sname)) => {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_CALL_NON_CALLABLE",
                                OvenVerdict::Raw,
                                span,
                                format!(
                                    "cannot call `sketch {sname}`: sketches are opaque placeholders with no implementation"
                                ),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError)
                            .with_repair(format!(
                                "Replace `sketch {sname}` with a concrete `fn {sname}(...)` definition before calling it."
                            )),
                        );
                    }
                    None => {}
                }
            }

            check_calls_in_expr(&callee.node, callee.span, scope, locals, diags);
            for (_, v) in using {
                check_calls_in_expr(&v.node, v.span, scope, locals, diags);
            }
            for a in args {
                check_calls_in_expr(&a.value.node, a.value.span, scope, locals, diags);
            }
        }
        Expr::Unary { expr: inner, .. }
        | Expr::InlineSample(inner)
        | Expr::Card(inner)
        | Expr::Prob(inner) => {
            check_calls_in_expr(&inner.node, inner.span, scope, locals, diags);
        }
        Expr::Binary { lhs, rhs, .. } => {
            check_calls_in_expr(&lhs.node, lhs.span, scope, locals, diags);
            check_calls_in_expr(&rhs.node, rhs.span, scope, locals, diags);
        }
        Expr::Field { base, .. } => {
            check_calls_in_expr(&base.node, base.span, scope, locals, diags);
        }
        Expr::Index { base, index } => {
            check_calls_in_expr(&base.node, base.span, scope, locals, diags);
            check_calls_in_expr(&index.node, index.span, scope, locals, diags);
        }
        Expr::Slice { base, start, end, .. } => {
            check_calls_in_expr(&base.node, base.span, scope, locals, diags);
            if let Some(s) = start {
                check_calls_in_expr(&s.node, s.span, scope, locals, diags);
            }
            if let Some(e) = end {
                check_calls_in_expr(&e.node, e.span, scope, locals, diags);
            }
        }
        Expr::Range { start, end, .. } => {
            check_calls_in_expr(&start.node, start.span, scope, locals, diags);
            check_calls_in_expr(&end.node, end.span, scope, locals, diags);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                check_calls_in_expr(&x.node, x.span, scope, locals, diags);
            }
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                if !matches!(k.node, Expr::Ident(_)) {
                    check_calls_in_expr(&k.node, k.span, scope, locals, diags);
                }
                check_calls_in_expr(&v.node, v.span, scope, locals, diags);
            }
        }
        Expr::ListComp {
            elem,
            var,
            iter,
            filter,
        }
        | Expr::SetComp {
            elem,
            var,
            iter,
            filter,
        } => {
            check_calls_in_expr(&iter.node, iter.span, scope, locals, diags);
            let mut inner = locals.clone();
            collect_pattern_bound_names(var, &mut inner);
            if let Some(f) = filter {
                check_calls_in_expr(&f.node, f.span, scope, &inner, diags);
            }
            check_calls_in_expr(&elem.node, elem.span, scope, &inner, diags);
        }
        Expr::Lambda { params, body } => {
            let mut inner = locals.clone();
            for p in params {
                if let Some(def) = &p.default {
                    check_calls_in_expr(&def.node, def.span, scope, &inner, diags);
                }
                inner.insert(p.name.clone());
            }
            match body {
                LambdaBody::Expr(e) => {
                    check_calls_in_expr(&e.node, e.span, scope, &inner, diags);
                }
                LambdaBody::Block(stmts) => {
                    check_calls_in_stmts(stmts, scope, &mut inner, diags);
                }
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            check_calls_in_expr(&cond.node, cond.span, scope, locals, diags);
            check_calls_in_expr(&then_expr.node, then_expr.span, scope, locals, diags);
            check_calls_in_expr(&else_expr.node, else_expr.span, scope, locals, diags);
        }
        Expr::Realizes { proto, func } => {
            check_calls_in_expr(&proto.node, proto.span, scope, locals, diags);
            check_calls_in_expr(&func.node, func.span, scope, locals, diags);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            check_calls_in_expr(&construction.node, construction.span, scope, locals, diags);
            check_calls_in_expr(&ideal.node, ideal.span, scope, locals, diags);
            if let Some(sim) = simulator {
                check_calls_in_expr(&sim.node, sim.span, scope, locals, diags);
            }
        }
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_)
        | Expr::Ident(_) => {}
    }
}

// ---------------------------------------------------------------------------
// 21. Wave 4 Scheme Contract & Body Diagnostics (from `ir.schemes`)
// ---------------------------------------------------------------------------

pub(super) fn emit_scheme_contract_diagnostics(ir: &TypedIr, diags: &mut Vec<DiagnosticEnvelope>) {
    for scheme in &ir.schemes {
        for finding in scheme
            .contract_diags
            .iter()
            .chain(scheme.body_warnings.iter())
        {
            let mut env = if finding.is_error {
                DiagnosticEnvelope::error(
                    finding.code.clone(),
                    OvenVerdict::Raw,
                    finding.span,
                    finding.message.clone(),
                )
                .with_cause(BurnCause::SyntaxOrTypeError)
            } else {
                DiagnosticEnvelope::warning(
                    finding.code.clone(),
                    finding.span,
                    finding.message.clone(),
                )
            };
            if !finding.repair.is_empty() {
                env = env.with_repair(finding.repair.clone());
            }
            diags.push(env);
        }
    }
}

// ---------------------------------------------------------------------------
// 23. Control-Flow Context & Declaration Well-Formedness (Spec 17 W5-D)
// ---------------------------------------------------------------------------

