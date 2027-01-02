use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::callee_base_name;
use crate::type_canon::{
    CanonType, FnSig, TypeAliasTable, canonicalize_type, comparison_rule, eval_const_u128,
    types_compatible,
};

use super::inverse_sig::inverse_sig_span_key;
use super::types_ops_calls::{
    apply_passthrough_to_ret, check_binary_op, check_call_arity_and_types, check_fn_value_call,
    check_struct_literal, infer_builtin_call_ret, instantiate_passthrough, param_names_of_sig,
    resolve_call_ret_with_passthrough,
};
use super::types_proto_stmt::check_value_against_expected;
use super::types_scope::{PassthroughVal, TypeMeta};
use super::types_stmt::{
    bind_pattern_type, check_stmts_types, check_tuple_destructure, infer_sampled_domain_type,
};

fn expr_dotted_prefix(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(name) => Some(name.clone()),
        Expr::Field { base, field } => Some(format!("{}.{field}", expr_dotted_prefix(&base.node)?)),
        _ => None,
    }
}

fn wrap_secret_ty(is_secret: bool, ty: CanonType) -> CanonType {
    if is_secret && !matches!(ty, CanonType::Secret(_) | CanonType::Any) {
        CanonType::Secret(Box::new(ty))
    } else {
        ty
    }
}

pub(super) fn join_inferred_types(a: CanonType, b: CanonType) -> CanonType {
    if a == b {
        return a;
    }
    match (a, b) {
        (CanonType::Secret(x), CanonType::Secret(y)) => {
            CanonType::Secret(Box::new(join_inferred_types(*x, *y)))
        }
        (CanonType::Secret(x), other) | (other, CanonType::Secret(x)) => {
            CanonType::Secret(Box::new(join_inferred_types(*x, other.strip_label().clone())))
        }
        (CanonType::Public(x), CanonType::Public(y)) => {
            CanonType::Public(Box::new(join_inferred_types(*x, *y)))
        }
        (CanonType::Public(x), other) | (other, CanonType::Public(x)) => {
            join_inferred_types(*x, other)
        }
        (CanonType::Any, _) | (_, CanonType::Any) => CanonType::Any,
        (x, y) if types_compatible(&x, &y) => x,
        _ => CanonType::Any,
    }
}

type LamMap = BTreeMap<String, (Vec<String>, PassthroughVal)>;
type CallPtMap = BTreeMap<(usize, usize), (Vec<String>, PassthroughVal)>;

fn merge_pt_env(dst: &mut BTreeMap<String, PassthroughVal>, src: &BTreeMap<String, PassthroughVal>) {
    for (k, v) in src { dst.entry(k.clone()).or_default().merge_from(v); }
}

fn merge_lam_maps(dst: &mut LamMap, src: LamMap) {
    for (k, v) in src { dst.entry(k).and_modify(|cur| { cur.1.merge_from(&v.1); }).or_insert(v); }
}

fn lookup_fn_pt(callee: &Expr, cur_mod: Option<&str>, sigs: &BTreeMap<String, FnSig>, meta: &TypeMeta, lams: &LamMap) -> Option<(Vec<String>, Vec<usize>, Vec<Vec<usize>>)> {
    match callee {
        Expr::Ident(name) => {
            if let Some((pnames, pt)) = lams.get(name) { return Some((pnames.clone(), pt.direct_vec(), pt.tuple_vec())); }
            if let Some(mp) = cur_mod {
                if let Some(sig) = meta.module_fns.get(mp).and_then(|m| m.get(name)) {
                    let d = meta.module_fn_passthrough.get(mp).and_then(|m| m.get(name)).cloned().unwrap_or_default();
                    let t = meta.module_fn_tuple_passthrough.get(mp).and_then(|m| m.get(name)).cloned().unwrap_or_default();
                    return Some((param_names_of_sig(sig), d, t));
                }
            }
            let sig = sigs.get(name)?;
            Some((param_names_of_sig(sig), meta.fn_passthrough.get(name).cloned().unwrap_or_default(), meta.fn_tuple_passthrough.get(name).cloned().unwrap_or_default()))
        }
        Expr::Field { base, field } => {
            let prefix = expr_dotted_prefix(&base.node)?;
            let sig = meta.module_fns.get(&prefix)?.get(field)?;
            let d = meta.module_fn_passthrough.get(&prefix).and_then(|m| m.get(field)).cloned().unwrap_or_default();
            let t = meta.module_fn_tuple_passthrough.get(&prefix).and_then(|m| m.get(field)).cloned().unwrap_or_default();
            Some((param_names_of_sig(sig), d, t))
        }
        _ => None,
    }
}

fn expr_passthrough_val(expr: &Expr, pv: &BTreeMap<String, PassthroughVal>, cur_mod: Option<&str>, sigs: &BTreeMap<String, FnSig>, meta: &TypeMeta, lams: &LamMap) -> PassthroughVal {
    match expr {
        Expr::Ident(name) => pv.get(name).cloned().unwrap_or_default(),
        Expr::Tuple(xs) => PassthroughVal { direct: BTreeSet::new(), tuple: xs.iter().map(|x| expr_passthrough_val(&x.node, pv, cur_mod, sigs, meta, lams).direct).collect() },
        Expr::Field { base, field } => field.parse::<usize>().ok().map(|i| expr_passthrough_val(&base.node, pv, cur_mod, sigs, meta, lams).project(i)).unwrap_or_default(),
        Expr::Index { base, index } => eval_const_u128(&index.node).and_then(|v| usize::try_from(v).ok()).map(|i| expr_passthrough_val(&base.node, pv, cur_mod, sigs, meta, lams).project(i)).unwrap_or_default(),
        Expr::IfExpr { then_expr, else_expr, .. } => {
            let mut out = expr_passthrough_val(&then_expr.node, pv, cur_mod, sigs, meta, lams);
            out.merge_from(&expr_passthrough_val(&else_expr.node, pv, cur_mod, sigs, meta, lams));
            out
        }
        Expr::Call { callee, args, .. } => {
            let av: Vec<_> = args.iter().map(|a| expr_passthrough_val(&a.value.node, pv, cur_mod, sigs, meta, lams)).collect();
            if let Expr::Lambda { params, body } = &callee.node {
                let (pnames, pt) = infer_lambda_passthrough(params, body, cur_mod, sigs, meta, lams);
                return instantiate_passthrough(&pnames, &pt.direct_vec(), &pt.tuple_vec(), args, &av);
            }
            lookup_fn_pt(&callee.node, cur_mod, sigs, meta, lams)
                .map(|(pn, d, t)| instantiate_passthrough(&pn, &d, &t, args, &av))
                .unwrap_or_default()
        }
        _ => PassthroughVal::default(),
    }
}

fn remove_pat_idents<V>(pat: &Pattern, map: &mut BTreeMap<String, V>) {
    let mut bound = Vec::new();
    crate::lower::collect_pattern_idents(pat, &mut bound);
    for b in bound { map.remove(&b); }
}

#[allow(clippy::too_many_arguments)]
fn walk_passthrough_stmts(stmts: &[Spanned<Stmt>], pv: &mut BTreeMap<String, PassthroughVal>, is_tail_block: bool, cur_mod: Option<&str>, sigs: &BTreeMap<String, FnSig>, meta: &TypeMeta, lams: &LamMap, ret: &mut PassthroughVal) {
    let last_idx = stmts.len().saturating_sub(1);
    for (idx, s) in stmts.iter().enumerate() {
        let is_tail = is_tail_block && idx == last_idx;
        match &s.node {
            Stmt::Assign { pattern, value, .. } => {
                let val = expr_passthrough_val(&value.node, pv, cur_mod, sigs, meta, lams);
                match pattern {
                    Pattern::Ident(name) => { pv.insert(name.clone(), val); }
                    Pattern::Tuple(ps) => for (i, p) in ps.iter().enumerate() {
                        if let Pattern::Ident(name) = p { pv.insert(name.clone(), val.project(i)); } else { remove_pat_idents(p, pv); }
                    },
                    _ => remove_pat_idents(pattern, pv),
                }
            }
            Stmt::Sample { pattern, .. } | Stmt::Recv { pattern, .. } => remove_pat_idents(pattern, pv),
            Stmt::Return(Some(e)) => { ret.merge_from(&expr_passthrough_val(&e.node, pv, cur_mod, sigs, meta, lams)); }
            Stmt::Expr(e) if is_tail => { ret.merge_from(&expr_passthrough_val(&e.node, pv, cur_mod, sigs, meta, lams)); }
            Stmt::If { then_branch, else_branch, .. } => {
                let (mut t_ps, mut e_ps) = (pv.clone(), pv.clone());
                walk_passthrough_stmts(then_branch, &mut t_ps, is_tail, cur_mod, sigs, meta, lams, ret);
                if let Some(eb) = else_branch { walk_passthrough_stmts(eb, &mut e_ps, is_tail, cur_mod, sigs, meta, lams, ret); }
                merge_pt_env(&mut t_ps, &e_ps);
                *pv = t_ps;
            }
            Stmt::Match { arms, .. } if !arms.is_empty() => {
                let mut merged = BTreeMap::new();
                for (pat, body) in arms {
                    let mut a_ps = pv.clone();
                    remove_pat_idents(pat, &mut a_ps);
                    walk_passthrough_stmts(body, &mut a_ps, is_tail, cur_mod, sigs, meta, lams, ret);
                    merge_pt_env(&mut merged, &a_ps);
                }
                *pv = merged;
            }
            Stmt::While { body, .. } | Stmt::Loop { body } => {
                let mut l_ps = pv.clone();
                walk_passthrough_stmts(body, &mut l_ps, false, cur_mod, sigs, meta, lams, ret);
                merge_pt_env(pv, &l_ps);
            }
            Stmt::For { var, body, .. } => {
                let mut l_ps = pv.clone();
                remove_pat_idents(var, &mut l_ps);
                walk_passthrough_stmts(body, &mut l_ps, false, cur_mod, sigs, meta, lams, ret);
                merge_pt_env(pv, &l_ps);
            }
            _ => {}
        }
    }
}

pub(super) fn infer_fn_pt_val(params: &[Param], body: &[Spanned<Stmt>], cur_mod: Option<&str>, sigs: &BTreeMap<String, FnSig>, meta: &TypeMeta) -> PassthroughVal {
    let mut pv = BTreeMap::new();
    for (idx, p) in params.iter().enumerate() {
        pv.insert(p.name.clone(), PassthroughVal { direct: BTreeSet::from([idx]), tuple: Vec::new() });
    }
    let (empty, mut ret) = (BTreeMap::new(), PassthroughVal::default());
    walk_passthrough_stmts(body, &mut pv, true, cur_mod, sigs, meta, &empty, &mut ret);
    ret
}

fn infer_lambda_passthrough(params: &[Param], body: &LambdaBody, cur_mod: Option<&str>, sigs: &BTreeMap<String, FnSig>, meta: &TypeMeta, lams: &LamMap) -> (Vec<String>, PassthroughVal) {
    let pnames: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
    let (mut pv, mut inner) = (BTreeMap::new(), lams.clone());
    for (idx, p) in params.iter().enumerate() {
        pv.insert(p.name.clone(), PassthroughVal { direct: BTreeSet::from([idx]), tuple: Vec::new() });
        inner.remove(&p.name);
    }
    let pt = match body {
        LambdaBody::Expr(e) => expr_passthrough_val(&e.node, &pv, cur_mod, sigs, meta, &inner),
        LambdaBody::Block(stmts) => {
            let mut rv = PassthroughVal::default();
            walk_passthrough_stmts(stmts, &mut pv, true, cur_mod, sigs, meta, &inner, &mut rv);
            rv
        }
    };
    (pnames, pt)
}

fn scan_expr_lambda_calls(expr: &Expr, sigs: &BTreeMap<String, FnSig>, meta: &TypeMeta, lams: &LamMap, out: &mut CallPtMap) {
    match expr {
        Expr::Call { callee, using, args } => {
            if let Expr::Ident(name) = &callee.node {
                if callee.span.start < callee.span.end {
                    if let Some(info) = lams.get(name) { out.insert((callee.span.start, callee.span.end), info.clone()); }
                }
            }
            scan_expr_lambda_calls(&callee.node, sigs, meta, lams, out);
            for (_, v) in using { scan_expr_lambda_calls(&v.node, sigs, meta, lams, out); }
            for a in args { scan_expr_lambda_calls(&a.value.node, sigs, meta, lams, out); }
        }
        Expr::Lambda { params, body } => {
            let mut inner = lams.clone();
            for p in params { inner.remove(&p.name); }
            match body {
                LambdaBody::Expr(e) => scan_expr_lambda_calls(&e.node, sigs, meta, &inner, out),
                LambdaBody::Block(stmts) => scan_stmts_lambda_calls(stmts, sigs, meta, &mut inner, out),
            }
        }
        Expr::Unary { expr: e, .. } | Expr::InlineSample(e) | Expr::Card(e) | Expr::Prob(e) | Expr::Field { base: e, .. } => {
            scan_expr_lambda_calls(&e.node, sigs, meta, lams, out);
        }
        Expr::Binary { lhs, rhs, .. } | Expr::Index { base: lhs, index: rhs } | Expr::Range { start: lhs, end: rhs, .. } => {
            scan_expr_lambda_calls(&lhs.node, sigs, meta, lams, out);
            scan_expr_lambda_calls(&rhs.node, sigs, meta, lams, out);
        }
        Expr::Slice { base, start, end, .. } => {
            scan_expr_lambda_calls(&base.node, sigs, meta, lams, out);
            if let Some(s) = start { scan_expr_lambda_calls(&s.node, sigs, meta, lams, out); }
            if let Some(e) = end { scan_expr_lambda_calls(&e.node, sigs, meta, lams, out); }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs { scan_expr_lambda_calls(&x.node, sigs, meta, lams, out); }
        }
        Expr::Map(entries) => for (k, v) in entries {
            scan_expr_lambda_calls(&k.node, sigs, meta, lams, out);
            scan_expr_lambda_calls(&v.node, sigs, meta, lams, out);
        },
        Expr::IfExpr { cond, then_expr, else_expr } => {
            scan_expr_lambda_calls(&cond.node, sigs, meta, lams, out);
            scan_expr_lambda_calls(&then_expr.node, sigs, meta, lams, out);
            scan_expr_lambda_calls(&else_expr.node, sigs, meta, lams, out);
        }
        Expr::ListComp { elem, iter, filter, .. } | Expr::SetComp { elem, iter, filter, .. } => {
            scan_expr_lambda_calls(&iter.node, sigs, meta, lams, out);
            if let Some(f) = filter { scan_expr_lambda_calls(&f.node, sigs, meta, lams, out); }
            scan_expr_lambda_calls(&elem.node, sigs, meta, lams, out);
        }
        _ => {}
    }
}

fn scan_stmts_lambda_calls(stmts: &[Spanned<Stmt>], sigs: &BTreeMap<String, FnSig>, meta: &TypeMeta, lams: &mut LamMap, out: &mut CallPtMap) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, value, .. } => {
                scan_expr_lambda_calls(&value.node, sigs, meta, lams, out);
                if let Pattern::Ident(name) = pattern {
                    match &value.node {
                        Expr::Lambda { params, body } => {
                            let (pnames, pt) = infer_lambda_passthrough(params, body, None, sigs, meta, lams);
                            if !pt.is_empty() { lams.insert(name.clone(), (pnames, pt)); } else { lams.remove(name); }
                        }
                        Expr::Ident(src) => if let Some(info) = lams.get(src).cloned() { lams.insert(name.clone(), info); } else { lams.remove(name); },
                        _ => { lams.remove(name); }
                    }
                } else { remove_pat_idents(pattern, lams); }
            }
            Stmt::Sample { pattern, dist, .. } => { scan_expr_lambda_calls(&dist.node, sigs, meta, lams, out); remove_pat_idents(pattern, lams); }
            Stmt::Recv { pattern, source, .. } => { scan_expr_lambda_calls(&source.node, sigs, meta, lams, out); remove_pat_idents(pattern, lams); }
            Stmt::Return(Some(e)) | Stmt::Expr(e) | Stmt::Output(e) | Stmt::Yield(e) | Stmt::Break(Some(e))
            | Stmt::Deliver { msg: e, .. } | Stmt::Send { msg: e, .. } | Stmt::Verify { cond: e, .. } | Stmt::Assert { cond: e, .. } => {
                scan_expr_lambda_calls(&e.node, sigs, meta, lams, out);
            }
            Stmt::Print(xs) | Stmt::Log(xs) => for x in xs { scan_expr_lambda_calls(&x.node, sigs, meta, lams, out); },
            Stmt::If { cond, then_branch, else_branch } => {
                scan_expr_lambda_calls(&cond.node, sigs, meta, lams, out);
                let mut then_l = lams.clone();
                scan_stmts_lambda_calls(then_branch, sigs, meta, &mut then_l, out);
                if let Some(eb) = else_branch {
                    let mut else_l = lams.clone();
                    scan_stmts_lambda_calls(eb, sigs, meta, &mut else_l, out);
                    merge_lam_maps(&mut then_l, else_l);
                }
                *lams = then_l;
            }
            Stmt::Match { scrutinee, arms } => {
                scan_expr_lambda_calls(&scrutinee.node, sigs, meta, lams, out);
                let mut merged = lams.clone();
                for (pat, body) in arms {
                    let mut arm_l = lams.clone();
                    remove_pat_idents(pat, &mut arm_l);
                    scan_stmts_lambda_calls(body, sigs, meta, &mut arm_l, out);
                    merge_lam_maps(&mut merged, arm_l);
                }
                *lams = merged;
            }
            Stmt::While { cond, body, .. } => {
                scan_expr_lambda_calls(&cond.node, sigs, meta, lams, out);
                let mut l = lams.clone();
                scan_stmts_lambda_calls(body, sigs, meta, &mut l, out);
                merge_lam_maps(lams, l);
            }
            Stmt::Loop { body } => {
                let mut l = lams.clone();
                scan_stmts_lambda_calls(body, sigs, meta, &mut l, out);
                merge_lam_maps(lams, l);
            }
            Stmt::For { var, iter, body } => {
                scan_expr_lambda_calls(&iter.node, sigs, meta, lams, out);
                let mut l = lams.clone();
                remove_pat_idents(var, &mut l);
                scan_stmts_lambda_calls(body, sigs, meta, &mut l, out);
                merge_lam_maps(lams, l);
            }
            _ => {}
        }
    }
}

pub(super) fn collect_lambda_call_passthroughs(stmts: &[Spanned<Stmt>], sigs: &BTreeMap<String, FnSig>, meta: &mut TypeMeta) {
    let (mut out, mut lams) = (BTreeMap::new(), BTreeMap::new());
    scan_stmts_lambda_calls(stmts, sigs, meta, &mut lams, &mut out);
    meta.lambda_call_pt = out;
}

fn resolve_field_type(
    base_node: &Expr,
    b_ty: &CanonType,
    field: &str,
    env: &BTreeMap<String, CanonType>,
    meta: &TypeMeta,
) -> CanonType {
    let is_secret = matches!(b_ty, CanonType::Secret(_));
    if let CanonType::Tuple(elems) = b_ty.strip_label() {
        if let Ok(idx) = field.parse::<usize>() {
            if let Some(elem_ty) = elems.get(idx) {
                return wrap_secret_ty(is_secret, elem_ty.clone());
            }
        }
    }
    if let CanonType::Named(sname) = b_ty.strip_label() {
        if let Some(fields) = meta.structs.get(sname) {
            if let Some((_, fty)) = fields.iter().find(|(n, _)| n == field) {
                return wrap_secret_ty(is_secret, fty.clone());
            }
        }
    }
    if let Some(prefix) = expr_dotted_prefix(base_node) {
        let root = prefix.split('.').next().unwrap_or(&prefix);
        if !env.contains_key(root)
            && meta.enums.get(&prefix).is_some_and(|vs| vs.contains(field))
        {
            return CanonType::Named(prefix);
        }
    }
    CanonType::Any
}

fn is_non_callable_value_type(ty: &CanonType) -> bool {
    matches!(
        ty.strip_label(),
        CanonType::Int
            | CanonType::Nat
            | CanonType::Float
            | CanonType::Bool
            | CanonType::Str
            | CanonType::Byte
            | CanonType::Bytes
            | CanonType::Unit
            | CanonType::Bits(_)
            | CanonType::Word(_)
            | CanonType::ZMod(_)
            | CanonType::Field(_)
            | CanonType::Array(_, _)
            | CanonType::Set(_)
            | CanonType::Map(_, _)
            | CanonType::Tuple(_)
            | CanonType::Qubit
            | CanonType::QReg
            | CanonType::Lattice
            | CanonType::Matrix
    )
}

pub(super) fn check_and_infer_expr(
    expr: &Expr,
    span: Span,
    env: &BTreeMap<String, CanonType>,
    aliases: &TypeAliasTable,
    sigs: &BTreeMap<String, FnSig>,
    meta: &TypeMeta,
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
                check_and_infer_expr(&inner.node, inner.span, env, aliases, sigs, meta, diags);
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
                    if matches!(inner_ty.strip_label(), CanonType::Bool | CanonType::Str) {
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
                    if matches!(inner_ty.strip_label(), CanonType::Str | CanonType::Float) {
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
                    if matches!(inner_ty.strip_label(), CanonType::Bool | CanonType::Str) {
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
            let l_ty =
                check_and_infer_expr(&lhs.node, lhs.span, env, aliases, sigs, meta, diags);
            let r_ty =
                check_and_infer_expr(&rhs.node, rhs.span, env, aliases, sigs, meta, diags);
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
            check_binary_op(*op, span, &l_ty, &r_ty, meta, diags)
        }
        Expr::Call {
            callee,
            using,
            args,
        } => {
            let (callee_base_ty, callee_ty) = match &callee.node {
                Expr::Field { base, field } => {
                    let b_ty = check_and_infer_expr(
                        &base.node, base.span, env, aliases, sigs, meta, diags,
                    );
                    let f_ty = resolve_field_type(&base.node, &b_ty, field, env, meta);
                    (Some(b_ty), f_ty)
                }
                other => {
                    let c_ty = check_and_infer_expr(
                        other, callee.span, env, aliases, sigs, meta, diags,
                    );
                    (None, c_ty)
                }
            };
            for (_, v) in using {
                let _ = check_and_infer_expr(&v.node, v.span, env, aliases, sigs, meta, diags);
            }
            let arg_tys: Vec<CanonType> = args
                .iter()
                .map(|a| {
                    check_and_infer_expr(&a.value.node, a.value.span, env, aliases, sigs, meta, diags)
                })
                .collect();

            // Static arity + argument type check for statically resolved inverse callees.
            if let Some(sig) = sigs.get(&inverse_sig_span_key(callee.span)) {
                check_call_arity_and_types("inverse function", sig, args, &arg_tys, span, diags);
                return sig.ret.clone();
            }

            // Static arity + argument type check for bare `Expr::Ident` calls.
            if let Expr::Ident(fname) = &callee.node {
                if !env.contains_key(fname) {
                    if let Some(sig) = sigs.get(fname) {
                        check_call_arity_and_types(fname, sig, args, &arg_tys, span, diags);
                        return resolve_call_ret_with_passthrough(
                            sig,
                            meta.fn_passthrough.get(fname).map(Vec::as_slice),
                            meta.fn_tuple_passthrough.get(fname).map(Vec::as_slice),
                            args,
                            &arg_tys,
                        );
                    }
                    if let Some(fields) = meta.structs.get(fname) {
                        check_struct_literal(fname, fields, args, &arg_tys, span, diags);
                        return CanonType::Named(fname.clone());
                    }
                } else if let Some(var_ty) = env.get(fname) {
                    match var_ty.strip_label() {
                        CanonType::Fn(param_tys, ret) => {
                            check_fn_value_call(fname, param_tys, args, &arg_tys, span, diags);
                            if let Some((pnames, pt)) = meta
                                .lambda_call_pt
                                .get(&(callee.span.start, callee.span.end))
                            {
                                return apply_passthrough_to_ret(
                                    ret,
                                    pnames,
                                    &pt.direct_vec(),
                                    &pt.tuple_vec(),
                                    args,
                                    &arg_tys,
                                );
                            }
                            return (**ret).clone();
                        }
                        other if is_non_callable_value_type(other) => {
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_CALL_NON_CALLABLE",
                                    OvenVerdict::Raw,
                                    span,
                                    format!("cannot call non-callable value `{fname}` of type `{var_ty}`"),
                                )
                                .with_cause(BurnCause::SyntaxOrTypeError)
                                .with_repair("Call a declared function, closure, or scheme method instead."),
                            );
                            return CanonType::Any;
                        }
                        _ => {}
                    }
                }
            } else if let Expr::Field { base, field } = &callee.node {
                // Qualified module/scheme call `M.f(...)` or `A.B.f(...)` (AUD-IR-19, w6_04).
                if let Some(prefix) = expr_dotted_prefix(&base.node) {
                    let root = prefix.split('.').next().unwrap_or(&prefix);
                    if !env.contains_key(root) {
                        if let Some(fns) = meta.module_fns.get(&prefix) {
                            if let Some(sig) = fns.get(field) {
                                check_call_arity_and_types(
                                    &format!("{prefix}.{field}"),
                                    sig,
                                    args,
                                    &arg_tys,
                                    span,
                                    diags,
                                );
                                let pt = meta
                                    .module_fn_passthrough
                                    .get(&prefix)
                                    .and_then(|m| m.get(field))
                                    .map(Vec::as_slice);
                                let tpt = meta
                                    .module_fn_tuple_passthrough
                                    .get(&prefix)
                                    .and_then(|m| m.get(field))
                                    .map(Vec::as_slice);
                                return resolve_call_ret_with_passthrough(sig, pt, tpt, args, &arg_tys);
                            } else if let Some(members) = meta.module_members.get(&prefix) {
                                if !members.contains(field) {
                                    diags.push(
                                        DiagnosticEnvelope::error(
                                            "E_NAME_UNDEFINED",
                                            OvenVerdict::Raw,
                                            callee.span,
                                            format!("module/scheme '{prefix}' has no member '{field}'"),
                                        )
                                        .with_cause(BurnCause::SyntaxOrTypeError)
                                        .with_repair(format!("Check the member name defined inside '{prefix}'.")),
                                    );
                                    return CanonType::Any;
                                }
                            }
                        }
                        if meta.enums.get(&prefix).is_some_and(|vs| vs.contains(field)) {
                            return CanonType::Named(prefix);
                        }
                    }
                }
                if let CanonType::Fn(param_tys, ret) = callee_ty.strip_label() {
                    check_fn_value_call("closure", param_tys, args, &arg_tys, span, diags);
                    return (**ret).clone();
                }
                if field == "get" {
                    if let Some(b_ty) = &callee_base_ty {
                        let is_secret = matches!(b_ty, CanonType::Secret(_));
                        let elem = match b_ty.strip_label() {
                            CanonType::Map(_, v) | CanonType::Array(v, _) => {
                                Some(wrap_secret_ty(is_secret, (**v).clone()))
                            }
                            _ => None,
                        };
                        if let Some(elem_ty) = elem {
                            return if let Some(def_ty) = arg_tys.get(1) {
                                join_inferred_types(elem_ty, def_ty.clone())
                            } else {
                                elem_ty
                            };
                        }
                    }
                }
            } else if let CanonType::Fn(param_tys, ret) = callee_ty.strip_label() {
                check_fn_value_call("closure", param_tys, args, &arg_tys, span, diags);
                if let Expr::Lambda { params, body } = &callee.node {
                    let (pnames, pt) =
                        infer_lambda_passthrough(params, body, None, sigs, meta, &BTreeMap::new());
                    return apply_passthrough_to_ret(
                        ret,
                        &pnames,
                        &pt.direct_vec(),
                        &pt.tuple_vec(),
                        args,
                        &arg_tys,
                    );
                }
                return (**ret).clone();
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
        Expr::Field { base, field } => {
            let b_ty =
                check_and_infer_expr(&base.node, base.span, env, aliases, sigs, meta, diags);
            resolve_field_type(&base.node, &b_ty, field, env, meta)
        }
        Expr::Index { base, index } => {
            let b_ty =
                check_and_infer_expr(&base.node, base.span, env, aliases, sigs, meta, diags);
            let _ = check_and_infer_expr(&index.node, index.span, env, aliases, sigs, meta, diags);
            let is_secret = matches!(b_ty, CanonType::Secret(_));
            let elem_ty = match b_ty.strip_label() {
                CanonType::Array(elem, _) => (**elem).clone(),
                CanonType::Bytes => CanonType::Byte,
                CanonType::Map(_, v) => (**v).clone(),
                CanonType::Tuple(elems) => {
                    if let Some(idx) =
                        eval_const_u128(&index.node).and_then(|v| usize::try_from(v).ok())
                    {
                        elems.get(idx).cloned().unwrap_or(CanonType::Any)
                    } else {
                        elems
                            .iter()
                            .cloned()
                            .reduce(join_inferred_types)
                            .unwrap_or(CanonType::Any)
                    }
                }
                _ => CanonType::Any,
            };
            wrap_secret_ty(is_secret, elem_ty)
        }
        Expr::Slice { base, start, end, .. } => {
            let b_ty =
                check_and_infer_expr(&base.node, base.span, env, aliases, sigs, meta, diags);
            if let Some(s) = start {
                let _ = check_and_infer_expr(&s.node, s.span, env, aliases, sigs, meta, diags);
            }
            if let Some(e) = end {
                let _ = check_and_infer_expr(&e.node, e.span, env, aliases, sigs, meta, diags);
            }
            match b_ty.strip_label() {
                CanonType::Array(elem, _) => CanonType::Array(elem.clone(), None),
                CanonType::Bytes => CanonType::Bytes,
                CanonType::Str => CanonType::Str,
                _ => CanonType::Any,
            }
        }
        Expr::Range { start, end, .. } => {
            let _ = check_and_infer_expr(&start.node, start.span, env, aliases, sigs, meta, diags);
            let _ = check_and_infer_expr(&end.node, end.span, env, aliases, sigs, meta, diags);
            CanonType::Array(Box::new(CanonType::Int), None)
        }
        Expr::Tuple(xs) => {
            if xs.is_empty() {
                CanonType::Unit
            } else {
                let elem_tys = xs
                    .iter()
                    .map(|x| {
                        check_and_infer_expr(&x.node, x.span, env, aliases, sigs, meta, diags)
                    })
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
                    let t =
                        check_and_infer_expr(&x.node, x.span, env, aliases, sigs, meta, diags);
                    elem_ty = Some(match elem_ty {
                        None => t,
                        Some(prev) => join_inferred_types(prev, t),
                    });
                }
                CanonType::Array(
                    Box::new(elem_ty.unwrap_or(CanonType::Any)),
                    Some(xs.len() as u64),
                )
            }
        }
        Expr::Set(xs) => {
            let mut elem_ty: Option<CanonType> = None;
            for x in xs {
                let t = check_and_infer_expr(&x.node, x.span, env, aliases, sigs, meta, diags);
                elem_ty = Some(match elem_ty {
                    None => t,
                    Some(prev) => join_inferred_types(prev, t),
                });
            }
            CanonType::Set(Box::new(elem_ty.unwrap_or(CanonType::Any)))
        }
        Expr::Map(entries) => {
            let mut key_ty: Option<CanonType> = None;
            let mut val_ty: Option<CanonType> = None;
            for (k, v) in entries {
                let kt = match &k.node {
                    Expr::Ident(name) => env.get(name).cloned().unwrap_or(CanonType::Any),
                    _ => check_and_infer_expr(&k.node, k.span, env, aliases, sigs, meta, diags),
                };
                let vt = check_and_infer_expr(&v.node, v.span, env, aliases, sigs, meta, diags);
                key_ty = Some(match key_ty {
                    None => kt,
                    Some(prev) => join_inferred_types(prev, kt),
                });
                val_ty = Some(match val_ty {
                    None => vt,
                    Some(prev) => join_inferred_types(prev, vt),
                });
            }
            CanonType::Map(
                Box::new(key_ty.unwrap_or(CanonType::Any)),
                Box::new(val_ty.unwrap_or(CanonType::Any)),
            )
        }
        Expr::ListComp {
            elem,
            var,
            iter,
            filter,
        } => {
            let iter_ty =
                check_and_infer_expr(&iter.node, iter.span, env, aliases, sigs, meta, diags);
            let mut inner = env.clone();
            let item_ty = match iter_ty.strip_label() {
                CanonType::Array(e, _) | CanonType::Set(e) => (**e).clone(),
                CanonType::Bytes => CanonType::Byte,
                _ => CanonType::Any,
            };
            check_tuple_destructure(var, &item_ty, span, "list comprehension binding", diags);
            bind_pattern_type(var, item_ty, &mut inner);
            if let Some(f) = filter {
                let f_ty =
                    check_and_infer_expr(&f.node, f.span, &inner, aliases, sigs, meta, diags);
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
            let e_ty =
                check_and_infer_expr(&elem.node, elem.span, &inner, aliases, sigs, meta, diags);
            CanonType::Array(Box::new(e_ty), None)
        }
        Expr::SetComp {
            elem,
            var,
            iter,
            filter,
        } => {
            let iter_ty =
                check_and_infer_expr(&iter.node, iter.span, env, aliases, sigs, meta, diags);
            let mut inner = env.clone();
            let item_ty = match iter_ty.strip_label() {
                CanonType::Array(e, _) | CanonType::Set(e) => (**e).clone(),
                CanonType::Bytes => CanonType::Byte,
                _ => CanonType::Any,
            };
            check_tuple_destructure(var, &item_ty, span, "set comprehension binding", diags);
            bind_pattern_type(var, item_ty, &mut inner);
            if let Some(f) = filter {
                let f_ty =
                    check_and_infer_expr(&f.node, f.span, &inner, aliases, sigs, meta, diags);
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
            let e_ty =
                check_and_infer_expr(&elem.node, elem.span, &inner, aliases, sigs, meta, diags);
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
                // AUD-IR-60: validate lambda parameter default values against declared types.
                if let Some(def) = &p.default {
                    let def_ty = check_and_infer_expr(
                        &def.node, def.span, &inner, aliases, sigs, meta, diags,
                    );
                    if p.ty.is_some() {
                        check_value_against_expected(
                            &def.node,
                            def.span,
                            &def_ty,
                            &t,
                            &format!("default value for lambda parameter '{}'", p.name),
                            diags,
                        );
                    }
                }
                inner.insert(p.name.clone(), t.clone());
                p_tys.push(t);
            }
            let ret_ty = match body {
                LambdaBody::Expr(e) => {
                    check_and_infer_expr(&e.node, e.span, &inner, aliases, sigs, meta, diags)
                }
                LambdaBody::Block(stmts) => {
                    check_stmts_types(
                        stmts, &mut inner, aliases, sigs, meta, None, None, false, diags,
                    );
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
            let cond_ty =
                check_and_infer_expr(&cond.node, cond.span, env, aliases, sigs, meta, diags);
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
            let t_ty = check_and_infer_expr(
                &then_expr.node, then_expr.span, env, aliases, sigs, meta, diags,
            );
            let e_ty = check_and_infer_expr(
                &else_expr.node, else_expr.span, env, aliases, sigs, meta, diags,
            );
            if t_ty == e_ty {
                t_ty
            } else if matches!(t_ty, CanonType::Any) {
                e_ty
            } else if matches!(e_ty, CanonType::Any) {
                t_ty
            } else if types_compatible(&t_ty, &e_ty) {
                t_ty
            } else {
                // AUD-IR-18: reject mismatched `if ... then ... else ...` branch types.
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        format!(
                            "`if` expression branches have incompatible types: `{t_ty}` vs `{e_ty}`"
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair("Make both branches of the `if` expression return compatible types."),
                );
                CanonType::Any
            }
        }
        Expr::InlineSample(inner) => {
            let _ = check_and_infer_expr(&inner.node, inner.span, env, aliases, sigs, meta, diags);
            infer_sampled_domain_type(&inner.node, aliases)
        }
        Expr::Card(inner) => {
            let _ = check_and_infer_expr(&inner.node, inner.span, env, aliases, sigs, meta, diags);
            CanonType::Nat
        }
        Expr::Prob(inner) => {
            let _ = check_and_infer_expr(&inner.node, inner.span, env, aliases, sigs, meta, diags);
            CanonType::Float
        }
        Expr::Realizes { .. } | Expr::Indiff { .. } => CanonType::Bool,
    }
}

