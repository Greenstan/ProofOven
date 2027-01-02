use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::lower::callee_base_name;
use crate::type_canon::{CanonType, TypeAliasTable, canonicalize_type};

use super::decreases_expr::substitute_locals;
use super::decreases_measure::{call_arg_for_param, eval_const_i128, expr_strictly_smaller_collection, expr_strictly_smaller_than_var};

pub(super) fn compute_call_sccs(adj: &[Vec<usize>]) -> Vec<Vec<usize>> {
    struct Tarjan<'a> {
        adj: &'a [Vec<usize>],
        index: usize,
        indices: Vec<Option<usize>>,
        lowlink: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        sccs: Vec<Vec<usize>>,
    }
    impl<'a> Tarjan<'a> {
        fn strongconnect(&mut self, v: usize) {
            self.indices[v] = Some(self.index);
            self.lowlink[v] = self.index;
            self.index += 1;
            self.stack.push(v);
            self.on_stack[v] = true;

            for &w in &self.adj[v] {
                if self.indices[w].is_none() {
                    self.strongconnect(w);
                    self.lowlink[v] = self.lowlink[v].min(self.lowlink[w]);
                } else if self.on_stack[w] {
                    if let Some(w_idx) = self.indices[w] {
                        self.lowlink[v] = self.lowlink[v].min(w_idx);
                    }
                }
            }

            if Some(self.lowlink[v]) == self.indices[v] {
                let mut scc = Vec::new();
                while let Some(w) = self.stack.pop() {
                    self.on_stack[w] = false;
                    scc.push(w);
                    if w == v {
                        break;
                    }
                }
                scc.sort();
                self.sccs.push(scc);
            }
        }
    }

    let n = adj.len();
    let mut state = Tarjan {
        adj,
        index: 0,
        indices: vec![None; n],
        lowlink: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        sccs: Vec::new(),
    };
    for v in 0..n {
        if state.indices[v].is_none() {
            state.strongconnect(v);
        }
    }
    state.sccs
}

pub(super) fn param_is_unsigned_type(param: &Param, aliases: &TypeAliasTable) -> bool {
    let Some(ty) = &param.ty else {
        return false;
    };
    match canonicalize_type(ty, aliases) {
        CanonType::Nat | CanonType::Byte | CanonType::Bits(_) | CanonType::Word(_) => true,
        CanonType::Named(name) => {
            let last = name.rsplit('.').next().unwrap_or(name.as_str());
            matches!(
                last,
                "Nat" | "UInt" | "U8" | "U16" | "U32" | "U64" | "U128" | "USize" | "Usize"
            )
        }
        _ => false,
    }
}

fn param_is_signed_int_type(param: &Param, aliases: &TypeAliasTable) -> bool {
    let Some(ty) = &param.ty else {
        return false;
    };
    match canonicalize_type(ty, aliases) {
        CanonType::Int => true,
        CanonType::Named(name) => {
            let last = name.rsplit('.').next().unwrap_or(name.as_str());
            matches!(last, "Int" | "I8" | "I16" | "I32" | "I64" | "I128")
        }
        _ => false,
    }
}

pub(super) fn measure_uses_signed_int(
    expr: &Expr,
    param_map: &BTreeMap<&str, &Param>,
    aliases: &TypeAliasTable,
) -> bool {
    match expr {
        Expr::Ident(name) => param_map
            .get(name.as_str())
            .is_some_and(|p| p.ty.is_none() || param_is_signed_int_type(p, aliases)),
        Expr::Call { callee, args, .. } => {
            if matches!(
                callee_base_name(&callee.node),
                Some("len" | "size" | "card" | "abs" | "bit_len" | "bitlen" | "popcount")
            ) {
                false
            } else {
                args.iter()
                    .any(|a| measure_uses_signed_int(&a.value.node, param_map, aliases))
            }
        }
        Expr::Card(_) => false,
        Expr::Field { field, .. } if matches!(field.as_str(), "len" | "length" | "size") => false,
        Expr::Binary { lhs, rhs, .. } => {
            measure_uses_signed_int(&lhs.node, param_map, aliases)
                || measure_uses_signed_int(&rhs.node, param_map, aliases)
        }
        Expr::Tuple(xs) => xs
            .iter()
            .any(|x| measure_uses_signed_int(&x.node, param_map, aliases)),
        Expr::Unary { expr: inner, .. } => {
            measure_uses_signed_int(&inner.node, param_map, aliases)
        }
        _ => false,
    }
}

pub(super) fn measure_proven_nonneg(
    expr: &Expr,
    param_map: &BTreeMap<&str, &Param>,
    aliases: &TypeAliasTable,
    nonneg_vars: &BTreeSet<String>,
    nonneg_diffs: &BTreeSet<(String, String)>,
) -> bool {
    match expr {
        Expr::Int(n) => *n >= 0,
        Expr::BigInt(raw) => !raw.trim().starts_with('-'),
        Expr::Ident(name) => {
            nonneg_vars.contains(name)
                || param_map
                    .get(name.as_str())
                    .is_some_and(|p| param_is_unsigned_type(p, aliases))
        }
        Expr::Card(_) => true,
        Expr::Field { field, .. } if matches!(field.as_str(), "len" | "length" | "size") => true,
        Expr::Call { callee, .. }
            if matches!(
                callee_base_name(&callee.node),
                Some("len" | "size" | "card" | "abs" | "bit_len" | "bitlen" | "popcount")
            ) =>
        {
            true
        }
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            measure_proven_nonneg(&lhs.node, param_map, aliases, nonneg_vars, nonneg_diffs)
                && measure_proven_nonneg(&rhs.node, param_map, aliases, nonneg_vars, nonneg_diffs)
        }
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => {
            if let (Expr::Ident(a), Expr::Ident(b)) = (&lhs.node, &rhs.node) {
                if nonneg_diffs.contains(&(a.clone(), b.clone())) {
                    return true;
                }
            }
            measure_proven_nonneg(&lhs.node, param_map, aliases, nonneg_vars, nonneg_diffs)
                && eval_const_i128(&rhs.node).is_some_and(|k| k <= 0)
        }
        Expr::Tuple(xs) => xs
            .iter()
            .all(|x| measure_proven_nonneg(&x.node, param_map, aliases, nonneg_vars, nonneg_diffs)),
        _ => false,
    }
}

pub(super) fn stmt_always_exits(stmts: &[Spanned<Stmt>]) -> bool {
    let Some(last) = stmts.last() else {
        return false;
    };
    match &last.node {
        Stmt::Return(_) | Stmt::Abort(_) | Stmt::Break(_) | Stmt::Continue => true,
        Stmt::If {
            then_branch,
            else_branch: Some(eb),
            ..
        } => stmt_always_exits(then_branch) && stmt_always_exits(eb),
        _ => false,
    }
}

pub(super) fn mutual_measure_strictly_decreases(
    caller_measure: &Expr,
    callee_measure: &Expr,
    callee_params: &[&str],
    call_args: &[(Option<String>, Expr)],
    pos_vars: &BTreeSet<String>,
    signed_params: &BTreeSet<&str>,
) -> bool {
    let mut subst = BTreeMap::new();
    for p in callee_params {
        if let Some(arg) = call_arg_for_param(p, callee_params, call_args) {
            subst.insert((*p).to_string(), arg.clone());
        }
    }
    let instantiated = substitute_locals(callee_measure, &subst, 8);
    expr_strictly_smaller_than_measure(&instantiated, caller_measure, pos_vars, signed_params)
}

fn expr_strictly_smaller_than_measure(
    inst: &Expr,
    caller_measure: &Expr,
    pos_vars: &BTreeSet<String>,
    signed_params: &BTreeSet<&str>,
) -> bool {
    match caller_measure {
        Expr::Ident(u_var) => expr_strictly_smaller_than_var(inst, u_var, pos_vars, signed_params),
        Expr::Call { callee, args, .. }
            if matches!(
                callee_base_name(&callee.node),
                Some("len" | "size" | "card" | "bit_len" | "bitlen")
            ) && args.len() == 1 =>
        {
            if let (
                Expr::Ident(u_var),
                Expr::Call { callee: c2, args: a2, .. },
            ) = (&args[0].value.node, inst)
            {
                callee_base_name(&c2.node) == callee_base_name(&callee.node)
                    && a2.len() == 1
                    && expr_strictly_smaller_collection(&a2[0].value.node, u_var)
            } else {
                false
            }
        }
        Expr::Card(inner) => match (&inner.node, inst) {
            (Expr::Ident(u_var), Expr::Card(inner2)) => {
                expr_strictly_smaller_collection(&inner2.node, u_var)
            }
            _ => false,
        },
        Expr::Tuple(u_elems) => {
            let Expr::Tuple(v_elems) = inst else {
                return false;
            };
            if u_elems.len() != v_elems.len() {
                return false;
            }
            for (u_e, v_e) in u_elems.iter().zip(v_elems.iter()) {
                if expr_strictly_smaller_than_measure(&v_e.node, &u_e.node, pos_vars, signed_params) {
                    return true;
                }
                if let (Some(uk), Some(vk)) = (eval_const_i128(&u_e.node), eval_const_i128(&v_e.node)) {
                    if uk > vk && vk >= 0 {
                        return true;
                    }
                }
                if v_e.node != u_e.node {
                    return false;
                }
            }
            false
        }
        _ => false,
    }
}

fn is_pure_measure_callee(name: &str) -> bool {
    matches!(
        name,
        "len" | "abs" | "size" | "card" | "min" | "max" | "bit_len" | "bitlen" | "log2"
    )
}

pub(super) fn collect_measure_var_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(s) => {
            out.insert(s.clone());
        }
        Expr::Call { callee, using, args } => {
            let skip_callee = matches!(&callee.node, Expr::Ident(c) if is_pure_measure_callee(c));
            if !skip_callee {
                collect_measure_var_idents(&callee.node, out);
            }
            for (_, e) in using {
                collect_measure_var_idents(&e.node, out);
            }
            for a in args {
                collect_measure_var_idents(&a.value.node, out);
            }
        }
        Expr::Field { base, .. } => collect_measure_var_idents(&base.node, out),
        Expr::Index { base, index } => {
            collect_measure_var_idents(&base.node, out);
            collect_measure_var_idents(&index.node, out);
        }
        Expr::Slice { base, start, end, .. } => {
            collect_measure_var_idents(&base.node, out);
            if let Some(s) = start {
                collect_measure_var_idents(&s.node, out);
            }
            if let Some(e) = end {
                collect_measure_var_idents(&e.node, out);
            }
        }
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => collect_measure_var_idents(&expr.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_measure_var_idents(&lhs.node, out);
            collect_measure_var_idents(&rhs.node, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_measure_var_idents(&x.node, out);
            }
        }
        Expr::Map(pairs) => {
            for (k, v) in pairs {
                collect_measure_var_idents(&k.node, out);
                collect_measure_var_idents(&v.node, out);
            }
        }
        Expr::ListComp { elem, iter, filter, .. } | Expr::SetComp { elem, iter, filter, .. } => {
            collect_measure_var_idents(&elem.node, out);
            collect_measure_var_idents(&iter.node, out);
            if let Some(f) = filter {
                collect_measure_var_idents(&f.node, out);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_measure_var_idents(&cond.node, out);
            collect_measure_var_idents(&then_expr.node, out);
            collect_measure_var_idents(&else_expr.node, out);
        }
        _ => {}
    }
}

