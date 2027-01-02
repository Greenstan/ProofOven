use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::format_expr;
use crate::type_canon::TypeAliasTable;
use crate::types::TypedIr;

use super::decreases_calls::collect_scope_calls;
use super::decreases_expr::collect_param_calls;
use super::decreases_measure::{eval_const_i128, measure_strictly_decreases};
use super::decreases_scc::{
    collect_measure_var_idents, compute_call_sccs, measure_proven_nonneg, measure_uses_signed_int,
    mutual_measure_strictly_decreases, param_is_unsigned_type,
};

pub(super) struct RecursiveCallSite {
    pub(super) callee_idx: usize,
    pub(super) span: Span,
    pub(super) resolved_args: Vec<(Option<String>, Expr)>,
    pub(super) nonneg_vars: BTreeSet<String>,
    pub(super) pos_vars: BTreeSet<String>,
    pub(super) nonzero_vars: BTreeSet<String>,
    pub(super) nonneg_diffs: BTreeSet<(String, String)>,
}

#[derive(Clone, Default)]
pub(super) struct NonnegCtx {
    pub(super) vars: BTreeSet<String>,
    pub(super) pos_vars: BTreeSet<String>,
    pub(super) nonzero_vars: BTreeSet<String>,
    pub(super) diffs: BTreeSet<(String, String)>,
}

impl NonnegCtx {
    pub(super) fn invalidate(&mut self, name: &str) {
        self.vars.remove(name);
        self.pos_vars.remove(name);
        self.nonzero_vars.remove(name);
        self.diffs.retain(|(a, b)| a != name && b != name);
    }

    fn record_ge(&mut self, hi: &Expr, lo: &Expr, strict: bool) {
        if let Expr::Ident(x) = hi {
            if let Some(k) = eval_const_i128(lo) {
                if (strict && k >= 0) || (!strict && k >= 1) {
                    self.vars.insert(x.clone());
                    self.pos_vars.insert(x.clone());
                } else if (strict && k >= -1) || (!strict && k >= 0) {
                    self.vars.insert(x.clone());
                }
            } else if let Expr::Ident(y) = lo {
                self.diffs.insert((x.clone(), y.clone()));
            }
        }
    }

    fn record_nonzero(&mut self, lhs: &Expr, rhs: &Expr) {
        if let Expr::Ident(x) = lhs {
            if eval_const_i128(rhs) == Some(0) {
                self.nonzero_vars.insert(x.clone());
            }
        } else if let Expr::Ident(x) = rhs {
            if eval_const_i128(lhs) == Some(0) {
                self.nonzero_vars.insert(x.clone());
            }
        }
    }

    pub(super) fn extract_cond(&mut self, cond: &Expr, negated: bool) {
        match cond {
            Expr::Unary { op: UnaryOp::Not, expr } => self.extract_cond(&expr.node, !negated),
            Expr::Binary { op: BinOp::And, lhs, rhs } if !negated => {
                self.extract_cond(&lhs.node, false);
                self.extract_cond(&rhs.node, false);
            }
            Expr::Binary { op: BinOp::Or, lhs, rhs } if negated => {
                self.extract_cond(&lhs.node, true);
                self.extract_cond(&rhs.node, true);
            }
            Expr::Binary { op, lhs, rhs } => match (op, negated) {
                (BinOp::Ge, false) | (BinOp::Lt, true) => self.record_ge(&lhs.node, &rhs.node, false),
                (BinOp::Gt, false) | (BinOp::Le, true) => self.record_ge(&lhs.node, &rhs.node, true),
                (BinOp::Le, false) | (BinOp::Gt, true) => self.record_ge(&rhs.node, &lhs.node, false),
                (BinOp::Lt, false) | (BinOp::Ge, true) => self.record_ge(&rhs.node, &lhs.node, true),
                (BinOp::Eq, true) | (BinOp::Ne, false) => self.record_nonzero(&lhs.node, &rhs.node),
                _ => {}
            },
            _ => {}
        }
    }
}

struct DecFnDeclRef<'a> {
    qname: String,
    name: &'a str,
    scope_path: Vec<String>,
    params: &'a [Param],
    decreases: Option<&'a Spanned<Expr>>,
    body: &'a [Spanned<Stmt>],
    span: Span,
}

fn collect_all_dec_fns<'a>(
    items: &'a [Spanned<TopDecl>],
    scope_path: &mut Vec<String>,
    out: &mut Vec<DecFnDeclRef<'a>>,
) {
    for item in items {
        match &item.node {
            TopDecl::Fn { name, params, decreases, body, .. } => {
                let qname = if scope_path.is_empty() {
                    name.clone()
                } else {
                    format!("{}.{name}", scope_path.join("."))
                };
                out.push(DecFnDeclRef {
                    qname,
                    name: name.as_str(),
                    scope_path: scope_path.clone(),
                    params,
                    decreases: decreases.as_ref(),
                    body,
                    span: item.span,
                });
            }
            TopDecl::Module { name, body, .. }
            | TopDecl::Scheme { name, body, .. }
            | TopDecl::Algebra { name, body, .. } => {
                scope_path.push(name.clone());
                collect_all_dec_fns(body, scope_path, out);
                scope_path.pop();
            }
            TopDecl::Reduction { name, methods, .. } if !methods.is_empty() => {
                scope_path.push(name.clone());
                collect_all_dec_fns(methods, scope_path, out);
                scope_path.pop();
            }
            _ => {}
        }
    }
}

pub(super) fn check_decreases_measures(
    ir: &TypedIr,
    all_decls: &[&Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let aliases = TypeAliasTable::from_decls(all_decls);
    let mut scope_fns: Vec<DecFnDeclRef<'_>> = Vec::new();
    let mut scope_path = Vec::new();
    collect_all_dec_fns(&ir.ast.items, &mut scope_path, &mut scope_fns);
    if scope_fns.is_empty() {
        return;
    }

    let mut fn_idx_by_qname: BTreeMap<String, usize> = BTreeMap::new();
    for (idx, f) in scope_fns.iter().enumerate() {
        fn_idx_by_qname.entry(f.qname.clone()).or_insert(idx);
    }

    let param_calls_by_fn: Vec<BTreeSet<usize>> = scope_fns
        .iter()
        .map(|f| collect_param_calls(f.params, f.body))
        .collect();

    let mut all_calls: Vec<Vec<RecursiveCallSite>> = Vec::with_capacity(scope_fns.len());
    let mut adj: Vec<Vec<usize>> = Vec::with_capacity(scope_fns.len());
    for f in &scope_fns {
        let mut local_defs: BTreeMap<String, Expr> = BTreeMap::new();
        let mut fn_aliases: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
        let mut nonneg_ctx = NonnegCtx::default();
        let mut calls: Vec<RecursiveCallSite> = Vec::new();
        collect_scope_calls(
            &fn_idx_by_qname,
            &f.scope_path,
            &param_calls_by_fn,
            f.body,
            &mut local_defs,
            &mut fn_aliases,
            &mut nonneg_ctx,
            &mut calls,
        );
        let targets: BTreeSet<usize> = calls.iter().map(|c| c.callee_idx).collect();
        adj.push(targets.into_iter().collect());
        all_calls.push(calls);
    }

    let sccs = compute_call_sccs(&adj);
    let mut scc_of: Vec<usize> = vec![0; scope_fns.len()];
    for (scc_id, members) in sccs.iter().enumerate() {
        for &m in members {
            if let Some(slot) = scc_of.get_mut(m) {
                *slot = scc_id;
            }
        }
    }

    for (u, f) in scope_fns.iter().enumerate() {
        let param_names: Vec<&str> = f.params.iter().map(|p| p.name.as_str()).collect();
        let param_set: BTreeSet<&str> = param_names.iter().copied().collect();
        let param_map: BTreeMap<&str, &Param> =
            f.params.iter().map(|p| (p.name.as_str(), p)).collect();
        let signed_params: BTreeSet<&str> = f
            .params
            .iter()
            .filter(|p| !param_is_unsigned_type(p, &aliases))
            .map(|p| p.name.as_str())
            .collect();

        let scc_members = &sccs[scc_of[u]];
        let has_self_edge = adj[u].contains(&u);
        let is_recursive = scc_members.len() > 1 || has_self_edge;
        let is_mutual = scc_members.len() > 1;
        let scc_set: BTreeSet<usize> = scc_members.iter().copied().collect();
        let cycle_calls: Vec<&RecursiveCallSite> = all_calls[u]
            .iter()
            .filter(|c| scc_set.contains(&c.callee_idx))
            .collect();

        match f.decreases {
            Some(measure_expr) => {
                let mut measure_vars = BTreeSet::new();
                collect_measure_var_idents(&measure_expr.node, &mut measure_vars);
                let unknown_vars: Vec<String> = measure_vars
                    .iter()
                    .filter(|v| !param_set.contains(v.as_str()))
                    .cloned()
                    .collect();
                if !unknown_vars.is_empty() {
                    let valid_params = if param_names.is_empty() {
                        "<none>".to_string()
                    } else {
                        param_names.join(", ")
                    };
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_LEAN_TERMINATION_UNPROVED",
                            OvenVerdict::Underbaked,
                            measure_expr.span,
                            format!(
                                "function '{}' declares `decreases {}` referencing undeclared identifier(s) [{}] (parameters: [{valid_params}])",
                                f.name,
                                format_expr(&measure_expr.node),
                                unknown_vars.join(", ")
                            ),
                        )
                        .with_cause(BurnCause::CapabilityGap)
                        .with_repair(format!(
                            "Specify a `decreases` measure using only parameter(s) of '{}' ({valid_params}).",
                            f.name
                        )),
                    );
                    continue;
                }

                if is_recursive && !cycle_calls.is_empty() {
                    if measure_vars.is_empty() {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_LEAN_TERMINATION_UNPROVED",
                                OvenVerdict::Underbaked,
                                measure_expr.span,
                                format!(
                                    "recursive function '{}' declares constant `decreases {}` which cannot strictly decrease on recursive calls",
                                    f.name,
                                    format_expr(&measure_expr.node)
                                ),
                            )
                            .with_cause(BurnCause::CapabilityGap)
                            .with_repair(format!(
                                "Specify a parameter-dependent `decreases` measure for '{}'.",
                                f.name
                            )),
                        );
                        continue;
                    }

                    let uses_signed_int =
                        measure_uses_signed_int(&measure_expr.node, &param_map, &aliases);
                    for call in &cycle_calls {
                        let mut call_pos_vars = call.pos_vars.clone();
                        for p in f.params {
                            if call.nonzero_vars.contains(&p.name)
                                && (param_is_unsigned_type(p, &aliases)
                                    || call.nonneg_vars.contains(&p.name))
                            {
                                call_pos_vars.insert(p.name.clone());
                            }
                        }
                        if uses_signed_int
                            && !measure_proven_nonneg(
                                &measure_expr.node,
                                &param_map,
                                &aliases,
                                &call.nonneg_vars,
                                &call.nonneg_diffs,
                            )
                        {
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_LEAN_TERMINATION_UNPROVED",
                                    OvenVerdict::Underbaked,
                                    call.span,
                                    format!(
                                        "function '{}' declares signed `Int` termination measure `decreases {}` which is not proven non-negative at recursive call",
                                        f.name,
                                        format_expr(&measure_expr.node)
                                    ),
                                )
                                .with_cause(BurnCause::CapabilityGap)
                                .with_repair(format!(
                                    "Type the measure parameter(s) as `Nat`/`UInt` or guard the recursive call with a non-negative base case (e.g. `if {} <= 0: return ...`).",
                                    format_expr(&measure_expr.node)
                                )),
                            );
                            continue;
                        }

                        if call.callee_idx == u {
                            if !measure_strictly_decreases(
                                &measure_expr.node,
                                &param_names,
                                &call.resolved_args,
                                &call_pos_vars,
                                &signed_params,
                            ) {
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_LEAN_TERMINATION_UNPROVED",
                                        OvenVerdict::Underbaked,
                                        call.span,
                                        format!(
                                            "recursive call to '{}' does not strictly decrease declared measure `decreases {}`",
                                            f.name,
                                            format_expr(&measure_expr.node)
                                        ),
                                    )
                                    .with_cause(BurnCause::CapabilityGap)
                                    .with_repair(format!(
                                        "Pass a strictly smaller argument for `{}` on every recursive call to '{}' (e.g. `n - 1`, `n / 2`, `a % b`, or `xs[1..]`).",
                                        format_expr(&measure_expr.node),
                                        f.name
                                    )),
                                );
                            }
                        } else {
                            let callee = &scope_fns[call.callee_idx];
                            match callee.decreases {
                                Some(callee_measure) => {
                                    let callee_params: Vec<&str> =
                                        callee.params.iter().map(|p| p.name.as_str()).collect();
                                    if !mutual_measure_strictly_decreases(
                                        &measure_expr.node,
                                        &callee_measure.node,
                                        &callee_params,
                                        &call.resolved_args,
                                        &call_pos_vars,
                                        &signed_params,
                                    ) {
                                        diags.push(
                                            DiagnosticEnvelope::error(
                                                "E_LEAN_TERMINATION_UNPROVED",
                                                OvenVerdict::Underbaked,
                                                call.span,
                                                format!(
                                                    "mutually recursive call from '{}' to '{}' does not strictly decrease declared measure `decreases {}`",
                                                    f.name,
                                                    callee.name,
                                                    format_expr(&measure_expr.node)
                                                ),
                                            )
                                            .with_cause(BurnCause::CapabilityGap)
                                            .with_repair(format!(
                                                "Pass arguments to '{}' so its `decreases {}` measure is strictly smaller than '{}'s `decreases {}`.",
                                                callee.name,
                                                format_expr(&callee_measure.node),
                                                f.name,
                                                format_expr(&measure_expr.node)
                                            )),
                                        );
                                    }
                                }
                                None => {
                                    diags.push(
                                        DiagnosticEnvelope::error(
                                            "E_LEAN_TERMINATION_UNPROVED",
                                            OvenVerdict::Underbaked,
                                            call.span,
                                            format!(
                                                "mutually recursive call from '{}' to '{}' cannot verify `decreases {}` because '{}' lacks a `decreases` measure",
                                                f.name,
                                                callee.name,
                                                format_expr(&measure_expr.node),
                                                callee.name
                                            ),
                                        )
                                        .with_cause(BurnCause::CapabilityGap)
                                        .with_repair(format!(
                                            "Add a compatible `decreases` measure to '{}'.",
                                            callee.name
                                        )),
                                    );
                                }
                            }
                        }
                    }
                }
            }
            None => {
                if ir.level == Level::L3 && is_recursive {
                    let hint_param = param_names.first().copied().unwrap_or("n");
                    let message = if is_mutual {
                        let cycle_names: Vec<&str> =
                            scc_members.iter().map(|&i| scope_fns[i].name).collect();
                        format!(
                            "mutually recursive function '{}' (cycle: [{}]) lacks a `decreases` termination measure required at level L3",
                            f.name,
                            cycle_names.join(", ")
                        )
                    } else {
                        format!(
                            "directly recursive function '{}' lacks a `decreases` termination measure required at level L3",
                            f.name
                        )
                    };
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_LEAN_TERMINATION_UNPROVED",
                            OvenVerdict::Underbaked,
                            f.span,
                            message,
                        )
                        .with_cause(BurnCause::CapabilityGap)
                        .with_repair(format!(
                            "Add a `decreases` measure to '{}' (e.g. `fn {}(...) decreases {hint_param}:`) whose measure strictly decreases on every recursive call.",
                            f.name, f.name
                        )),
                    );
                }
            }
        }
    }
}
