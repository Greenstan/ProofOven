//! Static resource-limit and syntactic typechecking helpers for `CoreV3`.

use super::types::{
    CoreExpr, CoreProg, CoreStmt, MAX_V3_EXPR_DEPTH, MAX_V3_EXPR_NODES, MAX_V3_STMTS,
};
use std::collections::BTreeMap;

/// Syntactic `CoreV3` value type tracked through statement prefixes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CoreType {
    Scalar,
    Bool,
    Group,
    State,
    Pair(Box<CoreType>, Box<CoreType>),
}

/// Tracked syntactic variable typing environment mirroring
/// `(scalar_vars, bool_vars, group_vars, state_vars)` in `CoreV3.lean`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CoreTypeEnv {
    vars: BTreeMap<String, CoreType>,
}

impl CoreTypeEnv {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn bind(&mut self, var: String, ty: CoreType) {
        self.vars.insert(var, ty);
    }

    pub fn get(&self, var: &str) -> Option<&CoreType> {
        self.vars.get(var)
    }

    pub fn is_scalar(&self, var: &str) -> bool {
        matches!(self.vars.get(var), Some(CoreType::Scalar))
    }

    pub fn is_bool(&self, var: &str) -> bool {
        matches!(self.vars.get(var), Some(CoreType::Bool))
    }

    pub fn is_group(&self, var: &str) -> bool {
        matches!(self.vars.get(var), Some(CoreType::Group))
    }

    pub fn is_state(&self, var: &str) -> bool {
        matches!(self.vars.get(var), Some(CoreType::State))
    }
}

pub(super) fn validate_expr_limits_v3(expr: &CoreExpr) -> Result<usize, String> {
    let mut stack: Vec<(&CoreExpr, usize)> = vec![(expr, 1)];
    let mut nodes: usize = 0;
    while let Some((e, depth)) = stack.pop() {
        if depth > MAX_V3_EXPR_DEPTH {
            return Err(format!(
                "CoreExpr depth {} exceeds limit {}",
                depth, MAX_V3_EXPR_DEPTH
            ));
        }
        nodes = nodes.saturating_add(1);
        if nodes > MAX_V3_EXPR_NODES {
            return Err(format!(
                "CoreExpr node count {} exceeds limit {}",
                nodes, MAX_V3_EXPR_NODES
            ));
        }
        match e {
            CoreExpr::Var(_)
            | CoreExpr::BoolLit(_)
            | CoreExpr::NatLit(_)
            | CoreExpr::AdvInit
            | CoreExpr::GGen => {}
            CoreExpr::GExp(a) | CoreExpr::GInv(a) | CoreExpr::Fst(a) | CoreExpr::Snd(a) => {
                stack.push((a, depth + 1));
            }
            CoreExpr::GMul(a, b)
            | CoreExpr::GPow(a, b)
            | CoreExpr::NatAdd(a, b)
            | CoreExpr::NatMul(a, b)
            | CoreExpr::Pair(a, b)
            | CoreExpr::EqBool(a, b)
            | CoreExpr::EqGroup(a, b) => {
                stack.push((b, depth + 1));
                stack.push((a, depth + 1));
            }
            CoreExpr::Ite(c, t, f) => {
                stack.push((f, depth + 1));
                stack.push((t, depth + 1));
                stack.push((c, depth + 1));
            }
            CoreExpr::WrongOp { args, .. } => {
                for a in args {
                    stack.push((a, depth + 1));
                }
            }
        }
    }
    Ok(nodes)
}

pub(super) fn validate_prog_limits_v3(label: &str, prog: &CoreProg) -> Result<(), String> {
    if prog.len() > MAX_V3_STMTS {
        return Err(format!(
            "{} statement count {} exceeds limit {}",
            label,
            prog.len(),
            MAX_V3_STMTS
        ));
    }
    let mut total_nodes: usize = 0;
    for (idx, stmt) in prog.iter().enumerate() {
        let mut check_e = |e: &CoreExpr| -> Result<(), String> {
            let n = validate_expr_limits_v3(e)
                .map_err(|err| format!("{} stmt {}: {}", label, idx, err))?;
            total_nodes = total_nodes.saturating_add(n);
            if total_nodes > MAX_V3_EXPR_NODES {
                return Err(format!(
                    "{} total expression nodes {} exceeds limit {}",
                    label, total_nodes, MAX_V3_EXPR_NODES
                ));
            }
            Ok(())
        };
        match stmt {
            CoreStmt::SampleScalar { .. } | CoreStmt::SampleBool { .. } => {}
            CoreStmt::LetBind { expr, .. } | CoreStmt::ReturnBool { expr } => check_e(expr)?,
            CoreStmt::AdvChoose { st_in, arg, .. } => {
                check_e(st_in)?;
                check_e(arg)?;
            }
            CoreStmt::AdvGuess { st_in, c1, c2, .. } => {
                check_e(st_in)?;
                check_e(c1)?;
                check_e(c2)?;
            }
        }
    }
    Ok(())
}

/// Infer the exact syntactic `CoreType` of `expr` in `env` (`None` if untyped or `WrongOp`).
pub fn infer_expr_type(env: &CoreTypeEnv, expr: &CoreExpr) -> Option<CoreType> {
    match expr {
        CoreExpr::Var(v) => env.get(v).cloned(),
        CoreExpr::BoolLit(_) => Some(CoreType::Bool),
        CoreExpr::NatLit(_) => Some(CoreType::Scalar),
        CoreExpr::AdvInit => Some(CoreType::State),
        CoreExpr::GGen => Some(CoreType::Group),
        CoreExpr::GExp(e) => match infer_expr_type(env, e)? {
            CoreType::Scalar => Some(CoreType::Group),
            _ => None,
        },
        CoreExpr::GMul(a, b) => match (infer_expr_type(env, a)?, infer_expr_type(env, b)?) {
            (CoreType::Group, CoreType::Group) => Some(CoreType::Group),
            _ => None,
        },
        CoreExpr::GPow(a, b) => match (infer_expr_type(env, a)?, infer_expr_type(env, b)?) {
            (CoreType::Group, CoreType::Scalar) => Some(CoreType::Group),
            _ => None,
        },
        CoreExpr::GInv(a) => match infer_expr_type(env, a)? {
            CoreType::Group => Some(CoreType::Group),
            _ => None,
        },
        CoreExpr::NatAdd(a, b) | CoreExpr::NatMul(a, b) => {
            match (infer_expr_type(env, a)?, infer_expr_type(env, b)?) {
                (CoreType::Scalar, CoreType::Scalar) => Some(CoreType::Scalar),
                _ => None,
            }
        }
        CoreExpr::Pair(a, b) => {
            let ta = infer_expr_type(env, a)?;
            let tb = infer_expr_type(env, b)?;
            Some(CoreType::Pair(Box::new(ta), Box::new(tb)))
        }
        CoreExpr::Fst(p) => match infer_expr_type(env, p)? {
            CoreType::Pair(ta, _) => Some(*ta),
            _ => None,
        },
        CoreExpr::Snd(p) => match infer_expr_type(env, p)? {
            CoreType::Pair(_, tb) => Some(*tb),
            _ => None,
        },
        CoreExpr::Ite(c, t, f) => {
            if infer_expr_type(env, c)? != CoreType::Bool {
                return None;
            }
            let tt = infer_expr_type(env, t)?;
            let tf = infer_expr_type(env, f)?;
            if tt == tf {
                Some(tt)
            } else {
                None
            }
        }
        CoreExpr::EqBool(a, b) => match (infer_expr_type(env, a)?, infer_expr_type(env, b)?) {
            (CoreType::Bool, CoreType::Bool) => Some(CoreType::Bool),
            _ => None,
        },
        CoreExpr::EqGroup(a, b) => match (infer_expr_type(env, a)?, infer_expr_type(env, b)?) {
            (CoreType::Group, CoreType::Group) => Some(CoreType::Bool),
            _ => None,
        },
        CoreExpr::WrongOp { .. } => None,
    }
}

/// Returns `true` iff `expr` is a well-typed group expression (`CoreType::Group`) in `env`.
pub fn is_group_expr(env: &CoreTypeEnv, expr: &CoreExpr) -> bool {
    infer_expr_type(env, expr) == Some(CoreType::Group)
}

fn typecheck_stmt(env: &mut CoreTypeEnv, stmt: &CoreStmt, is_last: bool) -> Result<(), String> {
    match stmt {
        CoreStmt::SampleScalar { var } => {
            if is_last {
                return Err("program must end with ReturnBool, not SampleScalar".to_string());
            }
            if var.trim().is_empty() {
                return Err("SampleScalar has empty binder name".to_string());
            }
            env.bind(var.clone(), CoreType::Scalar);
            Ok(())
        }
        CoreStmt::SampleBool { var } => {
            if is_last {
                return Err("program must end with ReturnBool, not SampleBool".to_string());
            }
            if var.trim().is_empty() {
                return Err("SampleBool has empty binder name".to_string());
            }
            env.bind(var.clone(), CoreType::Bool);
            Ok(())
        }
        CoreStmt::LetBind { var, expr } => {
            if is_last {
                return Err("program must end with ReturnBool, not LetBind".to_string());
            }
            if var.trim().is_empty() {
                return Err("LetBind has empty binder name".to_string());
            }
            let ty = infer_expr_type(env, expr)
                .ok_or_else(|| format!("LetBind `{}` has ill-typed expression", var))?;
            env.bind(var.clone(), ty);
            Ok(())
        }
        CoreStmt::AdvChoose {
            m0,
            m1,
            st_out,
            st_in,
            arg,
        } => {
            if is_last {
                return Err("program must end with ReturnBool, not AdvChoose".to_string());
            }
            if m0.trim().is_empty() || m1.trim().is_empty() || st_out.trim().is_empty() {
                return Err("AdvChoose has empty binder name".to_string());
            }
            if m0 == m1 || m0 == st_out || m1 == st_out {
                return Err(format!(
                    "AdvChoose binders ({}, {}, {}) must be distinct",
                    m0, m1, st_out
                ));
            }
            if infer_expr_type(env, st_in) != Some(CoreType::State) {
                return Err("AdvChoose `st_in` must have type State".to_string());
            }
            if infer_expr_type(env, arg) != Some(CoreType::Group) {
                return Err("AdvChoose `arg` must have type Group".to_string());
            }
            env.bind(m0.clone(), CoreType::Group);
            env.bind(m1.clone(), CoreType::Group);
            env.bind(st_out.clone(), CoreType::State);
            Ok(())
        }
        CoreStmt::AdvGuess {
            out,
            st_out,
            st_in,
            c1,
            c2,
        } => {
            if is_last {
                return Err("program must end with ReturnBool, not AdvGuess".to_string());
            }
            if out.trim().is_empty() || st_out.trim().is_empty() {
                return Err("AdvGuess has empty binder name".to_string());
            }
            if out == st_out {
                return Err(format!(
                    "AdvGuess binders ({}, {}) must be distinct",
                    out, st_out
                ));
            }
            if infer_expr_type(env, st_in) != Some(CoreType::State) {
                return Err("AdvGuess `st_in` must have type State".to_string());
            }
            if infer_expr_type(env, c1) != Some(CoreType::Group) {
                return Err("AdvGuess `c1` must have type Group".to_string());
            }
            if infer_expr_type(env, c2) != Some(CoreType::Group) {
                return Err("AdvGuess `c2` must have type Group".to_string());
            }
            env.bind(out.clone(), CoreType::Bool);
            env.bind(st_out.clone(), CoreType::State);
            Ok(())
        }
        CoreStmt::ReturnBool { expr } => {
            if !is_last {
                return Err("ReturnBool may only appear as the final statement".to_string());
            }
            if infer_expr_type(env, expr) != Some(CoreType::Bool) {
                return Err("ReturnBool expression must have type Bool".to_string());
            }
            Ok(())
        }
    }
}

/// Type-check an entire `CoreProg`, verifying every statement and expression is well-typed
/// in tracked `(scalar, bool, group, state)` variables and that the program ends with `ReturnBool`.
pub fn prog_well_typed(prog: &[CoreStmt]) -> Result<CoreTypeEnv, String> {
    if prog.is_empty() {
        return Err("CoreProg is empty".to_string());
    }
    let mut env = CoreTypeEnv::new();
    let last_idx = prog.len() - 1;
    for (idx, stmt) in prog.iter().enumerate() {
        typecheck_stmt(&mut env, stmt, idx == last_idx)
            .map_err(|e| format!("stmt {}: {}", idx, e))?;
    }
    Ok(env)
}

pub(super) fn typecheck_prefix(prefix: &[CoreStmt]) -> Result<CoreTypeEnv, String> {
    let mut env = CoreTypeEnv::new();
    for (idx, stmt) in prefix.iter().enumerate() {
        if matches!(stmt, CoreStmt::ReturnBool { .. }) {
            return Err(format!(
                "stmt {}: unexpected ReturnBool inside prefix",
                idx
            ));
        }
        typecheck_stmt(&mut env, stmt, false).map_err(|e| format!("stmt {}: {}", idx, e))?;
    }
    Ok(env)
}
