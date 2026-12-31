//! Spec 15 Slice 1 — Deep-embedded `CoreV3` semantic kernel mirror (`ProofCertificateV3`),
//! exact step checker (`check_equiv_steps_v3`, `check_ideal_half_v3`), exact finite-group
//! `CoreV3` executor (`eval_prog_fin_rust`), small-instance advantage curve analyzer
//! (`compute_advantage_curve`), and standalone Lean 4 V3 module emitter
//! (`emit_lean_v3_check_module`).
//!
//! Mirrors `lean/ProofOven/Kernel/CoreV3.lean` 1-to-1 with `#![forbid(unsafe_code)]`,
//! zero external dependencies beyond the crate's existing minimal set, and full
//! `wasm32-unknown-unknown` compatibility.

use crate::cert::{is_valid_blake3_hex, prescan_strict_json};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Required `schema_version` for `ProofCertificateV3`.
pub const CORE_V3_SCHEMA_VERSION: u32 = 3;

/// Maximum statements per `CoreProg` accepted by `check_cert_v3`.
pub const MAX_V3_STMTS: usize = 4_096;

/// Maximum proof steps per half (`real_steps` or `ideal_steps`) accepted by `check_cert_v3`.
pub const MAX_V3_STEPS: usize = 4_096;

/// Maximum AST depth of any `CoreExpr` accepted by `check_cert_v3`.
pub const MAX_V3_EXPR_DEPTH: usize = 128;

/// Maximum total AST nodes across a `CoreProg` or `CoreStepV3` expression.
pub const MAX_V3_EXPR_NODES: usize = 16_384;

/// Default exact-evaluation leaf budget for `eval_prog_fin_rust`.
pub const DEFAULT_FIN_EVAL_BUDGET: u128 = 2_000_000;

// ============================================================================
// 1. Deep-Embedded CoreV3 AST & Proof Steps (1-to-1 mirror of CoreV3.lean)
// ============================================================================

/// Pure deep-embedded `CoreV3` expression over an abstract cyclic group `Γ`,
/// natural scalars, booleans, pairs, and opaque adversary states.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum CoreExpr {
    Var(String),
    BoolLit(bool),
    NatLit(u64),
    AdvInit,
    GGen,
    GExp(Box<CoreExpr>),
    GMul(Box<CoreExpr>, Box<CoreExpr>),
    GPow(Box<CoreExpr>, Box<CoreExpr>),
    GInv(Box<CoreExpr>),
    NatAdd(Box<CoreExpr>, Box<CoreExpr>),
    NatMul(Box<CoreExpr>, Box<CoreExpr>),
    Pair(Box<CoreExpr>, Box<CoreExpr>),
    Fst(Box<CoreExpr>),
    Snd(Box<CoreExpr>),
    Ite(Box<CoreExpr>, Box<CoreExpr>, Box<CoreExpr>),
    EqBool(Box<CoreExpr>, Box<CoreExpr>),
    EqGroup(Box<CoreExpr>, Box<CoreExpr>),
    WrongOp { tag: String, args: Vec<CoreExpr> },
}

/// Deep-embedded `CoreV3` probabilistic game statement.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum CoreStmt {
    SampleScalar {
        var: String,
    },
    SampleBool {
        var: String,
    },
    LetBind {
        var: String,
        expr: CoreExpr,
    },
    AdvChoose {
        m0: String,
        m1: String,
        st_out: String,
        st_in: CoreExpr,
        arg: CoreExpr,
    },
    AdvGuess {
        out: String,
        st_out: String,
        st_in: CoreExpr,
        c1: CoreExpr,
        c2: CoreExpr,
    },
    ReturnBool {
        expr: CoreExpr,
    },
}

/// A `CoreV3` probabilistic program.
pub type CoreProg = Vec<CoreStmt>;

/// Verified algebraic rewrite rules over `CoreExpr`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum AlgRule {
    GenPowToExp,
    PowExp,
    MulExp,
    FstPair,
    SndPair,
    GMulComm,
    NatMulComm,
    EqBoolComm,
}

/// Machine-checkable `CoreV3` program-equivalence step mirroring `CoreV3.lean`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum CoreStepV3 {
    AlphaRename { stmt_idx: usize, new_name: String },
    InlineLet { stmt_idx: usize },
    DropDeadLet { stmt_idx: usize },
    RewriteExprAt { stmt_idx: usize, rule: AlgRule },
    SwapAdjacent { stmt_idx: usize },
    UniformGroupMask { stmt_idx: usize, mask_expr: CoreExpr },
}

// ============================================================================
// 2. ProofCertificateV3, BLAKE3 Digest, and CertCheckResultV3
// ============================================================================

/// Canonical Spec 15 Slice 1 semantic reduction certificate (`ProofCertificateV3`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProofCertificateV3 {
    pub schema_version: u32,
    pub theorem_name: String,
    pub scheme_name: String,
    pub notion_name: String,
    pub assumption_name: String,
    pub reduction_name: String,
    pub trusted_instance: Option<String>,
    pub cost_summary: String,
    pub core_blake3: String,
    pub real_game: CoreProg,
    pub ddh_real_composed: CoreProg,
    pub ddh_ideal_composed: CoreProg,
    pub real_steps: Vec<CoreStepV3>,
    pub ideal_steps: Vec<CoreStepV3>,
}

impl ProofCertificateV3 {
    /// Compute and populate `self.core_blake3` from all semantic and metadata fields
    /// (excluding `core_blake3` itself), matching V3 Slices 2/3/4 and `CoreV3Correct`.
    pub fn seal_core_blake3(&mut self) {
        self.core_blake3 = compute_cert_v3_blake3(self);
    }
}

/// Structured result returned by `check_cert_v3` and `check_cert_v3_json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CertCheckResultV3 {
    pub accepted: bool,
    pub core_blake3: String,
    pub real_steps_checked: usize,
    pub ideal_steps_checked: usize,
    pub error: Option<String>,
}

impl CertCheckResultV3 {
    fn accept(core_blake3: String, real_steps_checked: usize, ideal_steps_checked: usize) -> Self {
        Self {
            accepted: true,
            core_blake3,
            real_steps_checked,
            ideal_steps_checked,
            error: None,
        }
    }

    fn reject(
        core_blake3: String,
        real_steps_checked: usize,
        ideal_steps_checked: usize,
        error: impl Into<String>,
    ) -> Self {
        Self {
            accepted: false,
            core_blake3,
            real_steps_checked,
            ideal_steps_checked,
            error: Some(error.into()),
        }
    }
}

#[derive(Serialize)]
struct CertV3DigestPayload<'a> {
    schema_version: u32,
    theorem_name: &'a str,
    scheme_name: &'a str,
    notion_name: &'a str,
    assumption_name: &'a str,
    reduction_name: &'a str,
    trusted_instance: &'a Option<String>,
    cost_summary: &'a str,
    real_game: &'a CoreProg,
    ddh_real_composed: &'a CoreProg,
    ddh_ideal_composed: &'a CoreProg,
    real_steps: &'a [CoreStepV3],
    ideal_steps: &'a [CoreStepV3],
}

/// Compute the deterministic 64-char hex BLAKE3 digest over ALL semantic and metadata fields
/// of `ProofCertificateV3` (excluding `core_blake3` itself) (`RT-W1-1`).
pub fn compute_cert_v3_blake3(cert: &ProofCertificateV3) -> String {
    let payload = CertV3DigestPayload {
        schema_version: cert.schema_version,
        theorem_name: &cert.theorem_name,
        scheme_name: &cert.scheme_name,
        notion_name: &cert.notion_name,
        assumption_name: &cert.assumption_name,
        reduction_name: &cert.reduction_name,
        trusted_instance: &cert.trusted_instance,
        cost_summary: &cert.cost_summary,
        real_game: &cert.real_game,
        ddh_real_composed: &cert.ddh_real_composed,
        ddh_ideal_composed: &cert.ddh_ideal_composed,
        real_steps: &cert.real_steps,
        ideal_steps: &cert.ideal_steps,
    };
    let bytes = serde_json::to_vec(&payload).unwrap_or_default();
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"ProofOven.ProofCertificateV3.CoreDigest:");
    hasher.update(&bytes);
    hasher.finalize().to_hex().to_string()
}

/// Compute the canonical 64-char hex BLAKE3 digest of the canonical JSON encoding of
/// `(real, ddh_real, ddh_ideal)`.
pub fn compute_core_v3_blake3(
    real: &CoreProg,
    ddh_real: &CoreProg,
    ddh_ideal: &CoreProg,
) -> String {
    let bytes = serde_json::to_vec(&(real, ddh_real, ddh_ideal)).unwrap_or_default();
    blake3::hash(&bytes).to_hex().to_string()
}

// ============================================================================
// 3. Static Resource-Limit & Type-Environment Helpers
// ============================================================================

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

fn validate_expr_limits_v3(expr: &CoreExpr) -> Result<usize, String> {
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

fn validate_prog_limits_v3(label: &str, prog: &CoreProg) -> Result<(), String> {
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

fn typecheck_prefix(prefix: &[CoreStmt]) -> Result<CoreTypeEnv, String> {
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

// ============================================================================
// 4. Variable Footprints, Capture-Avoiding Substitution, and Algebraic Rules
// ============================================================================

fn collect_expr_fvs(expr: &CoreExpr, out: &mut BTreeSet<String>) {
    match expr {
        CoreExpr::Var(v) => {
            out.insert(v.clone());
        }
        CoreExpr::BoolLit(_) | CoreExpr::NatLit(_) | CoreExpr::AdvInit | CoreExpr::GGen => {}
        CoreExpr::GExp(a) | CoreExpr::GInv(a) | CoreExpr::Fst(a) | CoreExpr::Snd(a) => {
            collect_expr_fvs(a, out);
        }
        CoreExpr::GMul(a, b)
        | CoreExpr::GPow(a, b)
        | CoreExpr::NatAdd(a, b)
        | CoreExpr::NatMul(a, b)
        | CoreExpr::Pair(a, b)
        | CoreExpr::EqBool(a, b)
        | CoreExpr::EqGroup(a, b) => {
            collect_expr_fvs(a, out);
            collect_expr_fvs(b, out);
        }
        CoreExpr::Ite(c, t, f) => {
            collect_expr_fvs(c, out);
            collect_expr_fvs(t, out);
            collect_expr_fvs(f, out);
        }
        CoreExpr::WrongOp { args, .. } => {
            for a in args {
                collect_expr_fvs(a, out);
            }
        }
    }
}

pub fn expr_free_vars(expr: &CoreExpr) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    collect_expr_fvs(expr, &mut out);
    out
}

pub fn expr_has_var(var: &str, expr: &CoreExpr) -> bool {
    match expr {
        CoreExpr::Var(v) => v == var,
        CoreExpr::BoolLit(_) | CoreExpr::NatLit(_) | CoreExpr::AdvInit | CoreExpr::GGen => false,
        CoreExpr::GExp(a) | CoreExpr::GInv(a) | CoreExpr::Fst(a) | CoreExpr::Snd(a) => {
            expr_has_var(var, a)
        }
        CoreExpr::GMul(a, b)
        | CoreExpr::GPow(a, b)
        | CoreExpr::NatAdd(a, b)
        | CoreExpr::NatMul(a, b)
        | CoreExpr::Pair(a, b)
        | CoreExpr::EqBool(a, b)
        | CoreExpr::EqGroup(a, b) => expr_has_var(var, a) || expr_has_var(var, b),
        CoreExpr::Ite(c, t, f) => {
            expr_has_var(var, c) || expr_has_var(var, t) || expr_has_var(var, f)
        }
        CoreExpr::WrongOp { args, .. } => args.iter().any(|a| expr_has_var(var, a)),
    }
}

fn stmt_bound_vars(stmt: &CoreStmt) -> Vec<&str> {
    match stmt {
        CoreStmt::SampleScalar { var }
        | CoreStmt::SampleBool { var }
        | CoreStmt::LetBind { var, .. } => vec![var.as_str()],
        CoreStmt::AdvChoose { m0, m1, st_out, .. } => {
            vec![m0.as_str(), m1.as_str(), st_out.as_str()]
        }
        CoreStmt::AdvGuess { out, st_out, .. } => vec![out.as_str(), st_out.as_str()],
        CoreStmt::ReturnBool { .. } => vec![],
    }
}

fn stmt_binds_var(var: &str, stmt: &CoreStmt) -> bool {
    stmt_bound_vars(stmt).contains(&var)
}

fn stmt_read_free_vars(stmt: &CoreStmt) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    match stmt {
        CoreStmt::SampleScalar { .. } | CoreStmt::SampleBool { .. } => {}
        CoreStmt::LetBind { expr, .. } | CoreStmt::ReturnBool { expr } => {
            collect_expr_fvs(expr, &mut out);
        }
        CoreStmt::AdvChoose { st_in, arg, .. } => {
            collect_expr_fvs(st_in, &mut out);
            collect_expr_fvs(arg, &mut out);
        }
        CoreStmt::AdvGuess { st_in, c1, c2, .. } => {
            collect_expr_fvs(st_in, &mut out);
            collect_expr_fvs(c1, &mut out);
            collect_expr_fvs(c2, &mut out);
        }
    }
    out
}

fn stmt_reads_var(var: &str, stmt: &CoreStmt) -> bool {
    match stmt {
        CoreStmt::SampleScalar { .. } | CoreStmt::SampleBool { .. } => false,
        CoreStmt::LetBind { expr, .. } | CoreStmt::ReturnBool { expr } => expr_has_var(var, expr),
        CoreStmt::AdvChoose { st_in, arg, .. } => {
            expr_has_var(var, st_in) || expr_has_var(var, arg)
        }
        CoreStmt::AdvGuess { st_in, c1, c2, .. } => {
            expr_has_var(var, st_in) || expr_has_var(var, c1) || expr_has_var(var, c2)
        }
    }
}

fn prog_has_free_var(var: &str, prog: &[CoreStmt]) -> bool {
    for stmt in prog {
        if stmt_reads_var(var, stmt) {
            return true;
        }
        if stmt_binds_var(var, stmt) {
            return false;
        }
    }
    false
}

fn prog_has_bound_var(var: &str, prog: &[CoreStmt]) -> bool {
    prog.iter().any(|s| stmt_binds_var(var, s))
}

fn subst_expr(var: &str, rep: &CoreExpr, expr: &CoreExpr) -> CoreExpr {
    match expr {
        CoreExpr::Var(v) => {
            if v == var {
                rep.clone()
            } else {
                CoreExpr::Var(v.clone())
            }
        }
        CoreExpr::BoolLit(b) => CoreExpr::BoolLit(*b),
        CoreExpr::NatLit(n) => CoreExpr::NatLit(*n),
        CoreExpr::AdvInit => CoreExpr::AdvInit,
        CoreExpr::GGen => CoreExpr::GGen,
        CoreExpr::GExp(a) => CoreExpr::GExp(Box::new(subst_expr(var, rep, a))),
        CoreExpr::GMul(a, b) => CoreExpr::GMul(
            Box::new(subst_expr(var, rep, a)),
            Box::new(subst_expr(var, rep, b)),
        ),
        CoreExpr::GPow(a, b) => CoreExpr::GPow(
            Box::new(subst_expr(var, rep, a)),
            Box::new(subst_expr(var, rep, b)),
        ),
        CoreExpr::GInv(a) => CoreExpr::GInv(Box::new(subst_expr(var, rep, a))),
        CoreExpr::NatAdd(a, b) => CoreExpr::NatAdd(
            Box::new(subst_expr(var, rep, a)),
            Box::new(subst_expr(var, rep, b)),
        ),
        CoreExpr::NatMul(a, b) => CoreExpr::NatMul(
            Box::new(subst_expr(var, rep, a)),
            Box::new(subst_expr(var, rep, b)),
        ),
        CoreExpr::Pair(a, b) => CoreExpr::Pair(
            Box::new(subst_expr(var, rep, a)),
            Box::new(subst_expr(var, rep, b)),
        ),
        CoreExpr::Fst(a) => CoreExpr::Fst(Box::new(subst_expr(var, rep, a))),
        CoreExpr::Snd(a) => CoreExpr::Snd(Box::new(subst_expr(var, rep, a))),
        CoreExpr::Ite(c, t, f) => CoreExpr::Ite(
            Box::new(subst_expr(var, rep, c)),
            Box::new(subst_expr(var, rep, t)),
            Box::new(subst_expr(var, rep, f)),
        ),
        CoreExpr::EqBool(a, b) => CoreExpr::EqBool(
            Box::new(subst_expr(var, rep, a)),
            Box::new(subst_expr(var, rep, b)),
        ),
        CoreExpr::EqGroup(a, b) => CoreExpr::EqGroup(
            Box::new(subst_expr(var, rep, a)),
            Box::new(subst_expr(var, rep, b)),
        ),
        CoreExpr::WrongOp { tag, args } => CoreExpr::WrongOp {
            tag: tag.clone(),
            args: args.iter().map(|a| subst_expr(var, rep, a)).collect(),
        },
    }
}

fn subst_stmt_reads(var: &str, rep: &CoreExpr, stmt: &CoreStmt) -> CoreStmt {
    match stmt {
        CoreStmt::SampleScalar { var: v } => CoreStmt::SampleScalar { var: v.clone() },
        CoreStmt::SampleBool { var: v } => CoreStmt::SampleBool { var: v.clone() },
        CoreStmt::LetBind { var: v, expr } => CoreStmt::LetBind {
            var: v.clone(),
            expr: subst_expr(var, rep, expr),
        },
        CoreStmt::AdvChoose {
            m0,
            m1,
            st_out,
            st_in,
            arg,
        } => CoreStmt::AdvChoose {
            m0: m0.clone(),
            m1: m1.clone(),
            st_out: st_out.clone(),
            st_in: subst_expr(var, rep, st_in),
            arg: subst_expr(var, rep, arg),
        },
        CoreStmt::AdvGuess {
            out,
            st_out,
            st_in,
            c1,
            c2,
        } => CoreStmt::AdvGuess {
            out: out.clone(),
            st_out: st_out.clone(),
            st_in: subst_expr(var, rep, st_in),
            c1: subst_expr(var, rep, c1),
            c2: subst_expr(var, rep, c2),
        },
        CoreStmt::ReturnBool { expr } => CoreStmt::ReturnBool {
            expr: subst_expr(var, rep, expr),
        },
    }
}

/// Capture-avoiding substitution of `var -> rep` for free occurrences in `tail`.
/// Returns `Err` if any free variable of `rep` is shadowed before a free use of `var`.
fn subst_prog_free(var: &str, rep: &CoreExpr, tail: &[CoreStmt]) -> Result<CoreProg, String> {
    let rep_fvs = expr_free_vars(rep);
    let mut shadowed: BTreeSet<String> = BTreeSet::new();
    let mut out = Vec::with_capacity(tail.len());
    for (idx, stmt) in tail.iter().enumerate() {
        let new_stmt = if stmt_reads_var(var, stmt) {
            if let Some(captured) = rep_fvs.iter().find(|fv| shadowed.contains(*fv)) {
                return Err(format!(
                    "variable capture: `{}` is shadowed before free use of `{}`",
                    captured, var
                ));
            }
            subst_stmt_reads(var, rep, stmt)
        } else {
            stmt.clone()
        };
        out.push(new_stmt);
        if stmt_binds_var(var, stmt) {
            out.extend_from_slice(&tail[idx + 1..]);
            break;
        }
        for b in stmt_bound_vars(stmt) {
            shadowed.insert(b.to_string());
        }
    }
    Ok(out)
}

/// Apply `AlgRule` once at root if it matches, returning `Some(rewritten)`.
fn apply_alg_rule_root(rule: AlgRule, expr: &CoreExpr) -> Option<CoreExpr> {
    match (rule, expr) {
        (AlgRule::GenPowToExp, CoreExpr::GPow(base, exp)) if matches!(**base, CoreExpr::GGen) => {
            Some(CoreExpr::GExp(exp.clone()))
        }
        (AlgRule::PowExp, CoreExpr::GPow(base, y)) => match base.as_ref() {
            CoreExpr::GExp(x) => Some(CoreExpr::GExp(Box::new(CoreExpr::NatMul(
                x.clone(),
                y.clone(),
            )))),
            _ => None,
        },
        (AlgRule::MulExp, CoreExpr::GMul(lhs, rhs)) => match (lhs.as_ref(), rhs.as_ref()) {
            (CoreExpr::GExp(x), CoreExpr::GExp(y)) => Some(CoreExpr::GExp(Box::new(
                CoreExpr::NatAdd(x.clone(), y.clone()),
            ))),
            _ => None,
        },
        (AlgRule::FstPair, CoreExpr::Fst(inner)) => match inner.as_ref() {
            CoreExpr::Pair(a, _) => Some((**a).clone()),
            _ => None,
        },
        (AlgRule::SndPair, CoreExpr::Snd(inner)) => match inner.as_ref() {
            CoreExpr::Pair(_, b) => Some((**b).clone()),
            _ => None,
        },
        (AlgRule::GMulComm, CoreExpr::GMul(a, b)) => Some(CoreExpr::GMul(b.clone(), a.clone())),
        (AlgRule::NatMulComm, CoreExpr::NatMul(a, b)) => {
            Some(CoreExpr::NatMul(b.clone(), a.clone()))
        }
        (AlgRule::EqBoolComm, CoreExpr::EqBool(a, b)) => {
            Some(CoreExpr::EqBool(b.clone(), a.clone()))
        }
        _ => None,
    }
}

/// Single-pass bottom-up application of `rule` across `expr`.
fn rewrite_expr_with_rule(rule: AlgRule, expr: &CoreExpr) -> (CoreExpr, bool) {
    let (rebuilt, mut changed) = match expr {
        CoreExpr::Var(_)
        | CoreExpr::BoolLit(_)
        | CoreExpr::NatLit(_)
        | CoreExpr::AdvInit
        | CoreExpr::GGen => (expr.clone(), false),
        CoreExpr::GExp(a) => {
            let (a2, ca) = rewrite_expr_with_rule(rule, a);
            (CoreExpr::GExp(Box::new(a2)), ca)
        }
        CoreExpr::GMul(a, b) => {
            let (a2, ca) = rewrite_expr_with_rule(rule, a);
            let (b2, cb) = rewrite_expr_with_rule(rule, b);
            (CoreExpr::GMul(Box::new(a2), Box::new(b2)), ca || cb)
        }
        CoreExpr::GPow(a, b) => {
            let (a2, ca) = rewrite_expr_with_rule(rule, a);
            let (b2, cb) = rewrite_expr_with_rule(rule, b);
            (CoreExpr::GPow(Box::new(a2), Box::new(b2)), ca || cb)
        }
        CoreExpr::GInv(a) => {
            let (a2, ca) = rewrite_expr_with_rule(rule, a);
            (CoreExpr::GInv(Box::new(a2)), ca)
        }
        CoreExpr::NatAdd(a, b) => {
            let (a2, ca) = rewrite_expr_with_rule(rule, a);
            let (b2, cb) = rewrite_expr_with_rule(rule, b);
            (CoreExpr::NatAdd(Box::new(a2), Box::new(b2)), ca || cb)
        }
        CoreExpr::NatMul(a, b) => {
            let (a2, ca) = rewrite_expr_with_rule(rule, a);
            let (b2, cb) = rewrite_expr_with_rule(rule, b);
            (CoreExpr::NatMul(Box::new(a2), Box::new(b2)), ca || cb)
        }
        CoreExpr::Pair(a, b) => {
            let (a2, ca) = rewrite_expr_with_rule(rule, a);
            let (b2, cb) = rewrite_expr_with_rule(rule, b);
            (CoreExpr::Pair(Box::new(a2), Box::new(b2)), ca || cb)
        }
        CoreExpr::Fst(a) => {
            let (a2, ca) = rewrite_expr_with_rule(rule, a);
            (CoreExpr::Fst(Box::new(a2)), ca)
        }
        CoreExpr::Snd(a) => {
            let (a2, ca) = rewrite_expr_with_rule(rule, a);
            (CoreExpr::Snd(Box::new(a2)), ca)
        }
        CoreExpr::Ite(c, t, f) => {
            let (c2, cc) = rewrite_expr_with_rule(rule, c);
            let (t2, ct) = rewrite_expr_with_rule(rule, t);
            let (f2, cf) = rewrite_expr_with_rule(rule, f);
            (
                CoreExpr::Ite(Box::new(c2), Box::new(t2), Box::new(f2)),
                cc || ct || cf,
            )
        }
        CoreExpr::EqBool(a, b) => {
            let (a2, ca) = rewrite_expr_with_rule(rule, a);
            let (b2, cb) = rewrite_expr_with_rule(rule, b);
            (CoreExpr::EqBool(Box::new(a2), Box::new(b2)), ca || cb)
        }
        CoreExpr::EqGroup(a, b) => {
            let (a2, ca) = rewrite_expr_with_rule(rule, a);
            let (b2, cb) = rewrite_expr_with_rule(rule, b);
            (CoreExpr::EqGroup(Box::new(a2), Box::new(b2)), ca || cb)
        }
        CoreExpr::WrongOp { tag, args } => {
            let mut any = false;
            let new_args = args
                .iter()
                .map(|a| {
                    let (a2, ca) = rewrite_expr_with_rule(rule, a);
                    any |= ca;
                    a2
                })
                .collect();
            (
                CoreExpr::WrongOp {
                    tag: tag.clone(),
                    args: new_args,
                },
                any,
            )
        }
    };
    if let Some(applied) = apply_alg_rule_root(rule, &rebuilt) {
        changed = true;
        (applied, changed)
    } else {
        (rebuilt, changed)
    }
}

/// Replace every `GMul(mask_expr, GExp(Var(c)))` with `GExp(Var(c))`, failing if `c`
/// appears anywhere outside that exact masked form.
fn replace_group_mask_expr(
    c: &str,
    mask_expr: &CoreExpr,
    expr: &CoreExpr,
    replaced_any: &mut bool,
) -> Result<CoreExpr, String> {
    if let CoreExpr::GMul(lhs, rhs) = expr {
        if lhs.as_ref() == mask_expr {
            if let CoreExpr::GExp(inner) = rhs.as_ref() {
                if matches!(inner.as_ref(), CoreExpr::Var(v) if v == c) {
                    *replaced_any = true;
                    return Ok(CoreExpr::GExp(Box::new(CoreExpr::Var(c.to_string()))));
                }
            }
        }
    }
    match expr {
        CoreExpr::Var(v) => {
            if v == c {
                Err(format!(
                    "UniformGroupMask: unmasked occurrence of `{}` outside GMul(mask_expr, GExp(Var({})))",
                    c, c
                ))
            } else {
                Ok(CoreExpr::Var(v.clone()))
            }
        }
        CoreExpr::BoolLit(b) => Ok(CoreExpr::BoolLit(*b)),
        CoreExpr::NatLit(n) => Ok(CoreExpr::NatLit(*n)),
        CoreExpr::AdvInit => Ok(CoreExpr::AdvInit),
        CoreExpr::GGen => Ok(CoreExpr::GGen),
        CoreExpr::GExp(a) => Ok(CoreExpr::GExp(Box::new(replace_group_mask_expr(
            c,
            mask_expr,
            a,
            replaced_any,
        )?))),
        CoreExpr::GMul(a, b) => Ok(CoreExpr::GMul(
            Box::new(replace_group_mask_expr(c, mask_expr, a, replaced_any)?),
            Box::new(replace_group_mask_expr(c, mask_expr, b, replaced_any)?),
        )),
        CoreExpr::GPow(a, b) => Ok(CoreExpr::GPow(
            Box::new(replace_group_mask_expr(c, mask_expr, a, replaced_any)?),
            Box::new(replace_group_mask_expr(c, mask_expr, b, replaced_any)?),
        )),
        CoreExpr::GInv(a) => Ok(CoreExpr::GInv(Box::new(replace_group_mask_expr(
            c,
            mask_expr,
            a,
            replaced_any,
        )?))),
        CoreExpr::NatAdd(a, b) => Ok(CoreExpr::NatAdd(
            Box::new(replace_group_mask_expr(c, mask_expr, a, replaced_any)?),
            Box::new(replace_group_mask_expr(c, mask_expr, b, replaced_any)?),
        )),
        CoreExpr::NatMul(a, b) => Ok(CoreExpr::NatMul(
            Box::new(replace_group_mask_expr(c, mask_expr, a, replaced_any)?),
            Box::new(replace_group_mask_expr(c, mask_expr, b, replaced_any)?),
        )),
        CoreExpr::Pair(a, b) => Ok(CoreExpr::Pair(
            Box::new(replace_group_mask_expr(c, mask_expr, a, replaced_any)?),
            Box::new(replace_group_mask_expr(c, mask_expr, b, replaced_any)?),
        )),
        CoreExpr::Fst(a) => Ok(CoreExpr::Fst(Box::new(replace_group_mask_expr(
            c,
            mask_expr,
            a,
            replaced_any,
        )?))),
        CoreExpr::Snd(a) => Ok(CoreExpr::Snd(Box::new(replace_group_mask_expr(
            c,
            mask_expr,
            a,
            replaced_any,
        )?))),
        CoreExpr::Ite(cond, t, f) => Ok(CoreExpr::Ite(
            Box::new(replace_group_mask_expr(c, mask_expr, cond, replaced_any)?),
            Box::new(replace_group_mask_expr(c, mask_expr, t, replaced_any)?),
            Box::new(replace_group_mask_expr(c, mask_expr, f, replaced_any)?),
        )),
        CoreExpr::EqBool(a, b) => Ok(CoreExpr::EqBool(
            Box::new(replace_group_mask_expr(c, mask_expr, a, replaced_any)?),
            Box::new(replace_group_mask_expr(c, mask_expr, b, replaced_any)?),
        )),
        CoreExpr::EqGroup(a, b) => Ok(CoreExpr::EqGroup(
            Box::new(replace_group_mask_expr(c, mask_expr, a, replaced_any)?),
            Box::new(replace_group_mask_expr(c, mask_expr, b, replaced_any)?),
        )),
        CoreExpr::WrongOp { tag, args } => {
            let mut new_args = Vec::with_capacity(args.len());
            for a in args {
                new_args.push(replace_group_mask_expr(c, mask_expr, a, replaced_any)?);
            }
            Ok(CoreExpr::WrongOp {
                tag: tag.clone(),
                args: new_args,
            })
        }
    }
}

fn replace_group_mask_stmt(
    c: &str,
    mask_expr: &CoreExpr,
    stmt: &CoreStmt,
    replaced_any: &mut bool,
) -> Result<CoreStmt, String> {
    match stmt {
        CoreStmt::SampleScalar { var } => Ok(CoreStmt::SampleScalar { var: var.clone() }),
        CoreStmt::SampleBool { var } => Ok(CoreStmt::SampleBool { var: var.clone() }),
        CoreStmt::LetBind { var, expr } => Ok(CoreStmt::LetBind {
            var: var.clone(),
            expr: replace_group_mask_expr(c, mask_expr, expr, replaced_any)?,
        }),
        CoreStmt::AdvChoose {
            m0,
            m1,
            st_out,
            st_in,
            arg,
        } => Ok(CoreStmt::AdvChoose {
            m0: m0.clone(),
            m1: m1.clone(),
            st_out: st_out.clone(),
            st_in: replace_group_mask_expr(c, mask_expr, st_in, replaced_any)?,
            arg: replace_group_mask_expr(c, mask_expr, arg, replaced_any)?,
        }),
        CoreStmt::AdvGuess {
            out,
            st_out,
            st_in,
            c1,
            c2,
        } => Ok(CoreStmt::AdvGuess {
            out: out.clone(),
            st_out: st_out.clone(),
            st_in: replace_group_mask_expr(c, mask_expr, st_in, replaced_any)?,
            c1: replace_group_mask_expr(c, mask_expr, c1, replaced_any)?,
            c2: replace_group_mask_expr(c, mask_expr, c2, replaced_any)?,
        }),
        CoreStmt::ReturnBool { expr } => Ok(CoreStmt::ReturnBool {
            expr: replace_group_mask_expr(c, mask_expr, expr, replaced_any)?,
        }),
    }
}

fn is_adv_stmt(stmt: &CoreStmt) -> bool {
    matches!(stmt, CoreStmt::AdvChoose { .. } | CoreStmt::AdvGuess { .. })
}

fn can_swap_adjacent_kinds(s1: &CoreStmt, s2: &CoreStmt) -> bool {
    if matches!(s1, CoreStmt::ReturnBool { .. }) || matches!(s2, CoreStmt::ReturnBool { .. }) {
        return false;
    }
    if is_adv_stmt(s1) && is_adv_stmt(s2) {
        return false;
    }
    true
}

// ============================================================================
// 5. Exact Mirror Step Checker (`apply_step_v3`, `check_equiv_steps_v3`, `check_ideal_half_v3`)
// ============================================================================

/// Apply a single verified `CoreStepV3` to `prog`, enforcing exact `CoreV3.lean` preconditions.
pub fn apply_step_v3(prog: &CoreProg, step: &CoreStepV3) -> Result<CoreProg, String> {
    match step {
        CoreStepV3::AlphaRename { stmt_idx, new_name } => {
            if new_name.trim().is_empty() {
                return Err("AlphaRename: new_name must be non-empty".to_string());
            }
            let stmt = prog
                .get(*stmt_idx)
                .ok_or_else(|| format!("AlphaRename: stmt_idx {} out of bounds", stmt_idx))?;
            let next = stmt_idx
                .checked_add(1)
                .ok_or_else(|| format!("AlphaRename: stmt_idx {} overflow", stmt_idx))?;
            let tail = &prog[next..];
            if prog_has_bound_var(new_name, tail) || prog_has_free_var(new_name, tail) {
                return Err(format!(
                    "AlphaRename: `{}` is bound or free in tail after stmt {}",
                    new_name, stmt_idx
                ));
            }
            let (old_name, renamed_stmt) = match stmt {
                CoreStmt::SampleScalar { var } => (
                    var.as_str(),
                    CoreStmt::SampleScalar {
                        var: new_name.clone(),
                    },
                ),
                CoreStmt::SampleBool { var } => (
                    var.as_str(),
                    CoreStmt::SampleBool {
                        var: new_name.clone(),
                    },
                ),
                CoreStmt::LetBind { var, expr } => (
                    var.as_str(),
                    CoreStmt::LetBind {
                        var: new_name.clone(),
                        expr: expr.clone(),
                    },
                ),
                _ => {
                    return Err(format!(
                        "AlphaRename: stmt {} is not SampleScalar/SampleBool/LetBind",
                        stmt_idx
                    ));
                }
            };
            let new_tail = subst_prog_free(old_name, &CoreExpr::Var(new_name.clone()), tail)?;
            let mut out = Vec::with_capacity(prog.len());
            out.extend_from_slice(&prog[..*stmt_idx]);
            out.push(renamed_stmt);
            out.extend(new_tail);
            Ok(out)
        }

        CoreStepV3::InlineLet { stmt_idx } => {
            let stmt = prog
                .get(*stmt_idx)
                .ok_or_else(|| format!("InlineLet: stmt_idx {} out of bounds", stmt_idx))?;
            let CoreStmt::LetBind { var, expr } = stmt else {
                return Err(format!("InlineLet: stmt {} is not a LetBind", stmt_idx));
            };
            let next = stmt_idx
                .checked_add(1)
                .ok_or_else(|| format!("InlineLet: stmt_idx {} overflow", stmt_idx))?;
            let tail = &prog[next..];
            let new_tail = subst_prog_free(var, expr, tail)?;
            let mut out = Vec::with_capacity(prog.len().saturating_sub(1));
            out.extend_from_slice(&prog[..*stmt_idx]);
            out.extend(new_tail);
            Ok(out)
        }

        CoreStepV3::DropDeadLet { stmt_idx } => {
            let stmt = prog
                .get(*stmt_idx)
                .ok_or_else(|| format!("DropDeadLet: stmt_idx {} out of bounds", stmt_idx))?;
            let CoreStmt::LetBind { var, .. } = stmt else {
                return Err(format!("DropDeadLet: stmt {} is not a LetBind", stmt_idx));
            };
            let next = stmt_idx
                .checked_add(1)
                .ok_or_else(|| format!("DropDeadLet: stmt_idx {} overflow", stmt_idx))?;
            let tail = &prog[next..];
            if prog_has_free_var(var, tail) {
                return Err(format!(
                    "DropDeadLet: `{}` is still free in tail after stmt {}",
                    var, stmt_idx
                ));
            }
            let mut out = Vec::with_capacity(prog.len().saturating_sub(1));
            out.extend_from_slice(&prog[..*stmt_idx]);
            out.extend_from_slice(tail);
            Ok(out)
        }

        CoreStepV3::RewriteExprAt { stmt_idx, rule } => {
            let stmt = prog
                .get(*stmt_idx)
                .ok_or_else(|| format!("RewriteExprAt: stmt_idx {} out of bounds", stmt_idx))?;
            let (new_stmt, changed) = match stmt {
                CoreStmt::LetBind { var, expr } => {
                    let (e2, ch) = rewrite_expr_with_rule(*rule, expr);
                    (
                        CoreStmt::LetBind {
                            var: var.clone(),
                            expr: e2,
                        },
                        ch,
                    )
                }
                CoreStmt::AdvChoose {
                    m0,
                    m1,
                    st_out,
                    st_in,
                    arg,
                } => {
                    let (s2, c1) = rewrite_expr_with_rule(*rule, st_in);
                    let (a2, c2) = rewrite_expr_with_rule(*rule, arg);
                    (
                        CoreStmt::AdvChoose {
                            m0: m0.clone(),
                            m1: m1.clone(),
                            st_out: st_out.clone(),
                            st_in: s2,
                            arg: a2,
                        },
                        c1 || c2,
                    )
                }
                CoreStmt::AdvGuess {
                    out,
                    st_out,
                    st_in,
                    c1,
                    c2,
                } => {
                    let (s2, cs) = rewrite_expr_with_rule(*rule, st_in);
                    let (x1, cx1) = rewrite_expr_with_rule(*rule, c1);
                    let (x2, cx2) = rewrite_expr_with_rule(*rule, c2);
                    (
                        CoreStmt::AdvGuess {
                            out: out.clone(),
                            st_out: st_out.clone(),
                            st_in: s2,
                            c1: x1,
                            c2: x2,
                        },
                        cs || cx1 || cx2,
                    )
                }
                CoreStmt::ReturnBool { expr } => {
                    let (e2, ch) = rewrite_expr_with_rule(*rule, expr);
                    (CoreStmt::ReturnBool { expr: e2 }, ch)
                }
                CoreStmt::SampleScalar { .. } | CoreStmt::SampleBool { .. } => {
                    return Err(format!(
                        "RewriteExprAt: stmt {} has no expressions to rewrite",
                        stmt_idx
                    ));
                }
            };
            if !changed {
                return Err(format!(
                    "RewriteExprAt: rule {:?} did not match any subexpression at stmt {}",
                    rule, stmt_idx
                ));
            }
            let mut out = prog.clone();
            out[*stmt_idx] = new_stmt;
            Ok(out)
        }

        CoreStepV3::SwapAdjacent { stmt_idx } => {
            let Some(next) = stmt_idx.checked_add(1) else {
                return Err(format!(
                    "SwapAdjacent: stmt_idx {} + 1 overflows usize (len {})",
                    stmt_idx,
                    prog.len()
                ));
            };
            if next >= prog.len() {
                return Err(format!(
                    "SwapAdjacent: stmt_idx {} + 1 out of bounds (len {})",
                    stmt_idx,
                    prog.len()
                ));
            }
            let s1 = &prog[*stmt_idx];
            let s2 = &prog[next];
            if !can_swap_adjacent_kinds(s1, s2) {
                return Err(format!(
                    "SwapAdjacent: forbidden swap between stmt {} and stmt {} (Adv<->Adv and ReturnBool swaps are forbidden)",
                    stmt_idx,
                    next
                ));
            }
            let w1: BTreeSet<&str> = stmt_bound_vars(s1).into_iter().collect();
            let w2: BTreeSet<&str> = stmt_bound_vars(s2).into_iter().collect();
            let r1 = stmt_read_free_vars(s1);
            let r2 = stmt_read_free_vars(s2);

            if w1.iter().any(|v| w2.contains(v)) {
                return Err(format!(
                    "SwapAdjacent: write-write conflict between stmt {} and stmt {}",
                    stmt_idx,
                    next
                ));
            }
            if w1.iter().any(|v| r2.contains(*v)) {
                return Err(format!(
                    "SwapAdjacent: read-after-write conflict between stmt {} and stmt {}",
                    stmt_idx,
                    next
                ));
            }
            if w2.iter().any(|v| r1.contains(*v)) {
                return Err(format!(
                    "SwapAdjacent: write-after-read conflict between stmt {} and stmt {}",
                    stmt_idx,
                    next
                ));
            }

            let mut out = prog.clone();
            out.swap(*stmt_idx, next);
            Ok(out)
        }

        CoreStepV3::UniformGroupMask {
            stmt_idx,
            mask_expr,
        } => {
            validate_expr_limits_v3(mask_expr)?;
            let stmt = prog
                .get(*stmt_idx)
                .ok_or_else(|| format!("UniformGroupMask: stmt_idx {} out of bounds", stmt_idx))?;
            let CoreStmt::SampleScalar { var: c } = stmt else {
                return Err(format!(
                    "UniformGroupMask: stmt {} must be SampleScalar",
                    stmt_idx
                ));
            };
            let next = stmt_idx
                .checked_add(1)
                .ok_or_else(|| format!("UniformGroupMask: stmt_idx {} overflow", stmt_idx))?;
            let prefix = &prog[..*stmt_idx];
            let tail = &prog[next..];

            // Track (scalar_vars, bool_vars, group_vars, state_vars) through 0..stmt_idx.
            let env = typecheck_prefix(prefix)?;
            if !is_group_expr(&env, mask_expr) {
                return Err(format!(
                    "UniformGroupMask: mask_expr is not a well-typed Group expression before stmt {}",
                    stmt_idx
                ));
            }
            if expr_has_var(c, mask_expr) {
                return Err(format!(
                    "UniformGroupMask: sampled scalar `{}` must not appear free in mask_expr",
                    c
                ));
            }
            if prog_has_bound_var(c, tail) {
                return Err(format!(
                    "UniformGroupMask: sampled scalar `{}` must not be shadowed in tail",
                    c
                ));
            }

            let mask_fvs = expr_free_vars(mask_expr);
            let mut shadowed: BTreeSet<String> = BTreeSet::new();
            let mut new_tail = Vec::with_capacity(tail.len());
            let mut replaced_any = false;

            for tail_stmt in tail {
                if stmt_reads_var(c, tail_stmt) {
                    if let Some(sh) = mask_fvs.iter().find(|fv| shadowed.contains(*fv)) {
                        return Err(format!(
                            "UniformGroupMask: free var `{}` of mask_expr is shadowed before use of `{}`",
                            sh, c
                        ));
                    }
                    let transformed =
                        replace_group_mask_stmt(c, mask_expr, tail_stmt, &mut replaced_any)?;
                    new_tail.push(transformed);
                } else {
                    new_tail.push(tail_stmt.clone());
                }
                for b in stmt_bound_vars(tail_stmt) {
                    shadowed.insert(b.to_string());
                }
            }

            if !replaced_any {
                return Err(format!(
                    "UniformGroupMask: no GMul(mask_expr, GExp(Var({}))) occurrence found in tail",
                    c
                ));
            }

            let mut out = Vec::with_capacity(prog.len());
            out.extend_from_slice(&prog[..=*stmt_idx]);
            out.extend(new_tail);
            Ok(out)
        }
    }
}

/// Replay `steps` from `start` and verify exact equality with `target`.
pub fn check_equiv_steps_v3(
    start: &CoreProg,
    target: &CoreProg,
    steps: &[CoreStepV3],
) -> Result<(), String> {
    if steps.len() > MAX_V3_STEPS {
        return Err(format!(
            "step count {} exceeds limit {}",
            steps.len(),
            MAX_V3_STEPS
        ));
    }
    let mut cur = start.clone();
    for (idx, step) in steps.iter().enumerate() {
        cur = apply_step_v3(&cur, step).map_err(|e| format!("step {}: {}", idx, e))?;
        validate_prog_limits_v3("intermediate", &cur)
            .map_err(|e| format!("step {}: {}", idx, e))?;
    }
    if &cur != target {
        return Err(format!(
            "program equivalence mismatch after {} step(s): final program has {} stmt(s), expected {} stmt(s)",
            steps.len(),
            cur.len(),
            target.len()
        ));
    }
    Ok(())
}

/// Apply `ideal_steps` to `ddh_ideal` -> `p_final`, verify `prog_well_typed(&p_final)`,
/// and verify `p_final` ends with
/// `[SampleBool { var: b }, ReturnBool { expr: EqBool(Var(out), Var(b)) | EqBool(Var(b), Var(out)) }]`
/// where `out` is in `bool_vars` before the final `SampleBool`, `out != b`, and `b` is not free earlier.
pub fn check_ideal_half_v3(
    ddh_ideal: &CoreProg,
    ideal_steps: &[CoreStepV3],
) -> Result<CoreProg, String> {
    if ideal_steps.len() > MAX_V3_STEPS {
        return Err(format!(
            "ideal step count {} exceeds limit {}",
            ideal_steps.len(),
            MAX_V3_STEPS
        ));
    }
    let mut p_final = ddh_ideal.clone();
    for (idx, step) in ideal_steps.iter().enumerate() {
        p_final = apply_step_v3(&p_final, step).map_err(|e| format!("ideal step {}: {}", idx, e))?;
        validate_prog_limits_v3("ideal_intermediate", &p_final)
            .map_err(|e| format!("ideal step {}: {}", idx, e))?;
    }

    // Verify full syntactic well-typedness of `p_final`.
    let _ = prog_well_typed(&p_final).map_err(|e| format!("ideal p_final ill-typed: {}", e))?;

    if p_final.len() < 2 {
        return Err("ideal p_final must have at least 2 statements".to_string());
    }

    let prefix = &p_final[..p_final.len() - 2];
    let s_sample = &p_final[p_final.len() - 2];
    let s_ret = &p_final[p_final.len() - 1];

    let CoreStmt::SampleBool { var: b } = s_sample else {
        return Err(
            "ideal p_final penultimate statement must be SampleBool { var: b }".to_string(),
        );
    };
    let CoreStmt::ReturnBool { expr } = s_ret else {
        return Err("ideal p_final last statement must be ReturnBool".to_string());
    };

    let out_var = match expr {
        CoreExpr::EqBool(lhs, rhs) => match (lhs.as_ref(), rhs.as_ref()) {
            (CoreExpr::Var(a), CoreExpr::Var(c)) if c == b => a.as_str(),
            (CoreExpr::Var(a), CoreExpr::Var(c)) if a == b => c.as_str(),
            _ => {
                return Err(format!(
                    "ideal p_final ReturnBool must be EqBool(Var(out), Var({})) or EqBool(Var({}), Var(out))",
                    b, b
                ));
            }
        },
        _ => {
            return Err("ideal p_final ReturnBool expression must be EqBool".to_string());
        }
    };

    if out_var == b {
        return Err(format!(
            "ideal p_final coin-pairing requires out != b (both are `{}`)",
            b
        ));
    }
    if prog_has_free_var(b, prefix) {
        return Err(format!(
            "ideal p_final coin `{}` must not appear free earlier in prefix",
            b
        ));
    }

    let env_before_coin =
        typecheck_prefix(prefix).map_err(|e| format!("ideal prefix ill-typed: {}", e))?;
    if !env_before_coin.is_bool(out_var) {
        return Err(format!(
            "ideal p_final variable `{}` must be in bool_vars before SampleBool `{}`",
            out_var, b
        ));
    }

    Ok(p_final)
}

/// Check whether `e_real` and `e_ideal` arise from instantiating the EXACT SAME DDH
/// reduction expression with `(X, Y, Z) = (g^a, g^b, g^(a*b))` vs `(g^a, g^b, g^c)`,
/// ensuring exponents `a`, `b`, and `c` are NEVER accessed directly outside the DDH
/// challenge tuple (`R2-LEAN-03`, `W1-P2-01` — 1-to-1 mirror of `CoreV3.lean`).
fn ddh_expr_linked(a: &str, b: &str, c: &str, e1: &CoreExpr, e2: &CoreExpr) -> bool {
    match (e1, e2) {
        (CoreExpr::GExp(inner1), CoreExpr::GExp(inner2)) => match (inner1.as_ref(), inner2.as_ref()) {
            (CoreExpr::Var(x1), CoreExpr::Var(x2)) => {
                if x1 == a && x2 == a {
                    true
                } else if x1 == b && x2 == b {
                    true
                } else {
                    x1 == x2 && x1 != a && x1 != b && x1 != c
                }
            }
            (CoreExpr::NatMul(mx, my), CoreExpr::Var(z2)) => match (mx.as_ref(), my.as_ref()) {
                (CoreExpr::Var(x1), CoreExpr::Var(y1)) => {
                    ((x1 == a && y1 == b) || (x1 == b && y1 == a)) && z2 == c
                }
                _ => ddh_expr_linked(a, b, c, inner1, inner2),
            },
            _ => ddh_expr_linked(a, b, c, inner1, inner2),
        },
        (CoreExpr::Var(x1), CoreExpr::Var(x2)) => x1 == x2 && x1 != a && x1 != b && x1 != c,
        (CoreExpr::NatLit(n1), CoreExpr::NatLit(n2)) => n1 == n2,
        (CoreExpr::BoolLit(b1), CoreExpr::BoolLit(b2)) => b1 == b2,
        (CoreExpr::GGen, CoreExpr::GGen) => true,
        (CoreExpr::AdvInit, CoreExpr::AdvInit) => true,
        (CoreExpr::GPow(x1, y1), CoreExpr::GPow(x2, y2))
        | (CoreExpr::GMul(x1, y1), CoreExpr::GMul(x2, y2))
        | (CoreExpr::NatAdd(x1, y1), CoreExpr::NatAdd(x2, y2))
        | (CoreExpr::NatMul(x1, y1), CoreExpr::NatMul(x2, y2))
        | (CoreExpr::Pair(x1, y1), CoreExpr::Pair(x2, y2))
        | (CoreExpr::EqBool(x1, y1), CoreExpr::EqBool(x2, y2))
        | (CoreExpr::EqGroup(x1, y1), CoreExpr::EqGroup(x2, y2)) => {
            ddh_expr_linked(a, b, c, x1, x2) && ddh_expr_linked(a, b, c, y1, y2)
        }
        (CoreExpr::GInv(x1), CoreExpr::GInv(x2))
        | (CoreExpr::Fst(x1), CoreExpr::Fst(x2))
        | (CoreExpr::Snd(x1), CoreExpr::Snd(x2)) => ddh_expr_linked(a, b, c, x1, x2),
        (CoreExpr::Ite(c1, t1, f1), CoreExpr::Ite(c2, t2, f2)) => {
            ddh_expr_linked(a, b, c, c1, c2)
                && ddh_expr_linked(a, b, c, t1, t2)
                && ddh_expr_linked(a, b, c, f1, f2)
        }
        _ => false,
    }
}

/// Check whether two statements arise from the same DDH reduction body under
/// `(g^a, g^b, g^(a*b))` vs `(g^a, g^b, g^c)`, forbidding overwriting `a`, `b`, `c`.
fn ddh_stmt_linked(a: &str, b: &str, c: &str, s1: &CoreStmt, s2: &CoreStmt) -> bool {
    match (s1, s2) {
        (CoreStmt::SampleScalar { var: v1 }, CoreStmt::SampleScalar { var: v2 })
        | (CoreStmt::SampleBool { var: v1 }, CoreStmt::SampleBool { var: v2 }) => {
            v1 == v2 && v1 != a && v1 != b && v1 != c
        }
        (
            CoreStmt::LetBind { var: v1, expr: e1 },
            CoreStmt::LetBind { var: v2, expr: e2 },
        ) => v1 == v2 && v1 != a && v1 != b && v1 != c && ddh_expr_linked(a, b, c, e1, e2),
        (
            CoreStmt::AdvChoose {
                m0: m0_1,
                m1: m1_1,
                st_out: s_1,
                st_in: st_in1,
                arg: arg1,
            },
            CoreStmt::AdvChoose {
                m0: m0_2,
                m1: m1_2,
                st_out: s_2,
                st_in: st_in2,
                arg: arg2,
            },
        ) => {
            m0_1 == m0_2
                && m1_1 == m1_2
                && s_1 == s_2
                && m0_1 != a
                && m0_1 != b
                && m0_1 != c
                && m1_1 != a
                && m1_1 != b
                && m1_1 != c
                && s_1 != a
                && s_1 != b
                && s_1 != c
                && ddh_expr_linked(a, b, c, st_in1, st_in2)
                && ddh_expr_linked(a, b, c, arg1, arg2)
        }
        (
            CoreStmt::AdvGuess {
                out: o1,
                st_out: s_1,
                st_in: st_in1,
                c1: c1_1,
                c2: c2_1,
            },
            CoreStmt::AdvGuess {
                out: o2,
                st_out: s_2,
                st_in: st_in2,
                c1: c1_2,
                c2: c2_2,
            },
        ) => {
            o1 == o2
                && s_1 == s_2
                && o1 != a
                && o1 != b
                && o1 != c
                && s_1 != a
                && s_1 != b
                && s_1 != c
                && ddh_expr_linked(a, b, c, st_in1, st_in2)
                && ddh_expr_linked(a, b, c, c1_1, c1_2)
                && ddh_expr_linked(a, b, c, c2_1, c2_2)
        }
        (CoreStmt::ReturnBool { expr: e1 }, CoreStmt::ReturnBool { expr: e2 }) => {
            ddh_expr_linked(a, b, c, e1, e2)
        }
        _ => false,
    }
}

fn ddh_prog_body_linked(a: &str, b: &str, c: &str, p1: &[CoreStmt], p2: &[CoreStmt]) -> bool {
    p1.len() == p2.len()
        && p1
            .iter()
            .zip(p2.iter())
            .all(|(s1, s2)| ddh_stmt_linked(a, b, c, s1, s2))
}

/// Shared-reduction structural link verifier (`R2-LEAN-03`, `W1-P2-01`):
/// verifies that `ddh_real` and `ddh_ideal` arise from composing the EXACT SAME
/// reduction body `R(X, Y, Z)` with DDH-Real `(g^a, g^b, g^(a*b))` vs
/// DDH-Ideal `(g^a, g^b, g^c)`, matching `CoreV3.lean::checkDdhSharedReduction` 1-to-1.
pub fn check_ddh_shared_reduction(ddh_real: &CoreProg, ddh_ideal: &CoreProg) -> bool {
    let [CoreStmt::SampleScalar { var: a1 }, CoreStmt::SampleScalar { var: b1 }, body_real @ ..] =
        ddh_real.as_slice()
    else {
        return false;
    };
    let [CoreStmt::SampleScalar { var: a2 }, CoreStmt::SampleScalar { var: b2 }, CoreStmt::SampleScalar { var: c }, body_ideal @ ..] =
        ddh_ideal.as_slice()
    else {
        return false;
    };
    a1 == a2
        && b1 == b2
        && a1 != b1
        && c != a1
        && c != b1
        && !body_real.is_empty()
        && ddh_prog_body_linked(a1, b1, c, body_real, body_ideal)
}

/// Validate an optional `trusted_instance` claim against the recognized prime-order
/// cryptographic group registry (`G8`, `Opus RT-2-3`), rejecting composite/weak/unknown groups
/// such as `"Z_15 satisfies PrimeOrderGroup"` or `"Z_2 satisfies PrimeOrderGroup"` even in
/// standalone `check_cert_v3` verification.
pub fn validate_trusted_instance_v3(inst: &str) -> Result<(), String> {
    let trimmed = inst.trim();
    if trimmed.is_empty() {
        return Err("trusted_instance must be non-empty when present".to_string());
    }
    let (raw_group, bound_opt) = if let Some((lhs, rhs)) = trimmed.split_once(" satisfies ") {
        (lhs.trim(), Some(rhs.trim()))
    } else {
        (trimmed, None)
    };
    if let Some(bound) = bound_opt {
        if !matches!(
            bound,
            "PrimeOrderGroup" | "CyclicGroup" | "EllipticCurve" | "PrimeOrderCyclicGroup"
        ) {
            return Err(format!(
                "invalid trusted_instance group bound `{bound}`: expected PrimeOrderGroup"
            ));
        }
    }
    let group_token = if let Some((ns, g)) = raw_group.split_once('.') {
        let ns_lower = ns.trim().to_ascii_lowercase();
        if !matches!(ns_lower.as_str(), "curve" | "group" | "curves" | "groups" | "ec") {
            return Err(format!(
                "unrecognized trusted_instance group namespace `{ns}` in `{inst}`"
            ));
        }
        g.trim()
    } else {
        raw_group
    };
    if group_token.is_empty()
        || !group_token
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_')
    {
        return Err(format!(
            "malformed trusted_instance group name `{group_token}` in `{inst}`"
        ));
    }
    let norm: String = group_token
        .chars()
        .filter(|c| c.is_ascii_alphanumeric())
        .map(|c| c.to_ascii_lowercase())
        .collect();
    let is_known = matches!(
        norm.as_str(),
        "p192"
            | "nistp192"
            | "secp192r1"
            | "p224"
            | "nistp224"
            | "secp224r1"
            | "p256"
            | "nistp256"
            | "secp256r1"
            | "p384"
            | "nistp384"
            | "secp384r1"
            | "p521"
            | "nistp521"
            | "secp521r1"
            | "secp256k1"
            | "ristretto255"
            | "decaf448"
            | "pallas"
            | "vesta"
            | "starkcurve"
            | "bn254"
    );
    if !is_known {
        return Err(format!(
            "unrecognized or non-prime-order trusted_instance group `{group_token}` in `{inst}`"
        ));
    }
    Ok(())
}

/// Verify a `ProofCertificateV3` end-to-end:
/// - `schema_version == 3`, non-empty metadata fields,
/// - `core_blake3` matches recomputed digest of `(real_game, ddh_real_composed, ddh_ideal_composed)`,
/// - deterministic resource limits on all programs and steps,
/// - syntactic well-typedness of `real_game`, `ddh_real_composed`, and `ddh_ideal_composed`,
/// - `check_equiv_steps_v3(&real_game, &ddh_real_composed, &real_steps)`,
/// - `check_ideal_half_v3(&ddh_ideal_composed, &ideal_steps)`.
pub fn check_cert_v3(cert: &ProofCertificateV3) -> CertCheckResultV3 {
    let computed_digest = compute_cert_v3_blake3(cert);

    if cert.schema_version != CORE_V3_SCHEMA_VERSION {
        return CertCheckResultV3::reject(
            computed_digest,
            0,
            0,
            format!(
                "invalid schema_version: expected {}, found {}",
                CORE_V3_SCHEMA_VERSION, cert.schema_version
            ),
        );
    }

    for (field, val) in [
        ("theorem_name", cert.theorem_name.as_str()),
        ("scheme_name", cert.scheme_name.as_str()),
        ("notion_name", cert.notion_name.as_str()),
        ("assumption_name", cert.assumption_name.as_str()),
        ("reduction_name", cert.reduction_name.as_str()),
        ("cost_summary", cert.cost_summary.as_str()),
    ] {
        if val.trim().is_empty() {
            return CertCheckResultV3::reject(
                computed_digest,
                0,
                0,
                format!("certificate field `{}` must be non-empty", field),
            );
        }
    }

    // RT-W1-1: Slice 1 `CoreV3` strictly proves IND-CPA security from a DDH assumption;
    // reject forged notion/assumption metadata claims (such as `"IND_CCA2"`).
    if cert.notion_name != "IND_CPA" {
        return CertCheckResultV3::reject(
            computed_digest,
            0,
            0,
            format!(
                "invalid Slice 1 notion_name `{}`: CoreV3 Slice 1 only certifies `IND_CPA`",
                cert.notion_name
            ),
        );
    }
    let assump_upper = cert.assumption_name.to_ascii_uppercase();
    if assump_upper != "DDH" && !assump_upper.starts_with("DDH(") {
        return CertCheckResultV3::reject(
            computed_digest,
            0,
            0,
            format!(
                "invalid Slice 1 assumption_name `{}`: CoreV3 Slice 1 only certifies `DDH` reductions",
                cert.assumption_name
            ),
        );
    }

    if let Some(ref inst) = cert.trusted_instance {
        if let Err(err) = validate_trusted_instance_v3(inst) {
            return CertCheckResultV3::reject(computed_digest, 0, 0, err);
        }
    }

    if !is_valid_blake3_hex(&cert.core_blake3) || cert.core_blake3 != computed_digest {
        return CertCheckResultV3::reject(
            computed_digest.clone(),
            0,
            0,
            format!(
                "core_blake3 mismatch: claimed `{}`, computed `{}`",
                cert.core_blake3, computed_digest
            ),
        );
    }

    if let Err(err) = validate_prog_limits_v3("real_game", &cert.real_game)
        .and_then(|_| validate_prog_limits_v3("ddh_real_composed", &cert.ddh_real_composed))
        .and_then(|_| validate_prog_limits_v3("ddh_ideal_composed", &cert.ddh_ideal_composed))
    {
        return CertCheckResultV3::reject(computed_digest, 0, 0, err);
    }

    if cert.real_steps.len() > MAX_V3_STEPS {
        return CertCheckResultV3::reject(
            computed_digest,
            0,
            0,
            format!(
                "real_steps length {} exceeds limit {}",
                cert.real_steps.len(),
                MAX_V3_STEPS
            ),
        );
    }
    if cert.ideal_steps.len() > MAX_V3_STEPS {
        return CertCheckResultV3::reject(
            computed_digest,
            0,
            0,
            format!(
                "ideal_steps length {} exceeds limit {}",
                cert.ideal_steps.len(),
                MAX_V3_STEPS
            ),
        );
    }

    if let Err(err) = prog_well_typed(&cert.real_game) {
        return CertCheckResultV3::reject(
            computed_digest,
            0,
            0,
            format!("real_game ill-typed: {}", err),
        );
    }
    if let Err(err) = prog_well_typed(&cert.ddh_real_composed) {
        return CertCheckResultV3::reject(
            computed_digest,
            0,
            0,
            format!("ddh_real_composed ill-typed: {}", err),
        );
    }
    if let Err(err) = prog_well_typed(&cert.ddh_ideal_composed) {
        return CertCheckResultV3::reject(
            computed_digest,
            0,
            0,
            format!("ddh_ideal_composed ill-typed: {}", err),
        );
    }

    if !check_ddh_shared_reduction(&cert.ddh_real_composed, &cert.ddh_ideal_composed) {
        return CertCheckResultV3::reject(
            computed_digest,
            0,
            0,
            "ddh_real_composed and ddh_ideal_composed failed shared DDH reduction link check (check_ddh_shared_reduction)",
        );
    }

    if let Err(err) =
        check_equiv_steps_v3(&cert.real_game, &cert.ddh_real_composed, &cert.real_steps)
    {
        return CertCheckResultV3::reject(
            computed_digest,
            0,
            0,
            format!("real equivalence failed: {}", err),
        );
    }

    if let Err(err) = check_ideal_half_v3(&cert.ddh_ideal_composed, &cert.ideal_steps) {
        return CertCheckResultV3::reject(
            computed_digest,
            cert.real_steps.len(),
            0,
            format!("ideal half failed: {}", err),
        );
    }

    CertCheckResultV3::accept(
        computed_digest,
        cert.real_steps.len(),
        cert.ideal_steps.len(),
    )
}

/// Strictly parse (rejecting duplicate JSON keys, unknown fields, excessive depth/size,
/// and trailing garbage) and verify a `ProofCertificateV3` JSON payload.
pub fn check_cert_v3_json(json: &str) -> CertCheckResultV3 {
    let raw_digest = blake3::hash(json.as_bytes()).to_hex().to_string();

    if let Err(reason) = prescan_strict_json(json) {
        return CertCheckResultV3::reject(
            raw_digest,
            0,
            0,
            format!("strict JSON prescan rejected payload: {}", reason),
        );
    }

    match serde_json::from_str::<ProofCertificateV3>(json) {
        Ok(cert) => check_cert_v3(&cert),
        Err(err) => CertCheckResultV3::reject(
            raw_digest,
            0,
            0,
            format!("malformed ProofCertificateV3 JSON: {}", err),
        ),
    }
}

// ============================================================================
// 6. Exact Finite-Group CoreV3 Executor & Small-Instance Advantage Curves
// ============================================================================

/// Built-in adversary strategies for exact small-instance `CoreV3` execution (Spec 15 §3.5).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum FinAdvStrategy {
    /// Submits `(g^0, g^1)` and guesses `c2 == g^1`.
    /// Catches mask-dropped schemes with advantage 0.500; shrinks as `1/(2q)` on honest ElGamal.
    MaskDropDistinguisher,
    /// Submits `(g^0, g^1)` and guesses `c2 == c1 * g^1`.
    /// Catches missing-`sk` / `c2 = m * c1` schemes with advantage 0.500; shrinks on honest ElGamal.
    CiphertextMatchDistinguisher,
    /// Submits `(g^0, g^1)`. If `AdvChoose.arg` leaks a raw scalar `sk` (directly or in a pair),
    /// decrypts `c2 * (c1^sk)^-1 == g^1` (advantage 0.500). Otherwise tests `c2 == pk * g^1`
    /// (catches `r`-dropped encryption; shrinks as `1/(2q)` on honest ElGamal).
    KeyRecoveryDistinguisher,
    /// Fixed deterministic strategy submitting `(g^m0, g^m1)` and guessing `c2 == g^guess_if_c2`.
    DeterministicConstant {
        m0: u64,
        m1: u64,
        guess_if_c2: u64,
    },
}

/// Concrete adversary specification for exact finite-group evaluation over `Fin q`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FinAdversary {
    pub name: String,
    pub coins: u64,
    pub strategy: FinAdvStrategy,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct FinAdvState {
    seen_pk: Option<u64>,
    leaked_scalar: Option<u128>,
    last_coin: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum FinVal {
    Nat(u128),
    Bool(bool),
    Group(u64),
    State(FinAdvState),
    Pair(Box<FinVal>, Box<FinVal>),
}

impl FinVal {
    fn as_nat(&self) -> u128 {
        match self {
            FinVal::Nat(n) => *n,
            FinVal::Group(g) => *g as u128,
            FinVal::Bool(b) => u128::from(*b),
            FinVal::State(_) | FinVal::Pair(_, _) => 0,
        }
    }

    fn as_group(&self, q: u64) -> u64 {
        match self {
            FinVal::Group(g) => *g % q,
            FinVal::Nat(n) => (*n % q as u128) as u64,
            FinVal::Bool(b) => u64::from(*b) % q,
            FinVal::State(_) | FinVal::Pair(_, _) => 0,
        }
    }

    fn as_bool(&self) -> bool {
        match self {
            FinVal::Bool(b) => *b,
            FinVal::Nat(n) => *n != 0,
            FinVal::Group(g) => *g != 0,
            FinVal::State(_) | FinVal::Pair(_, _) => false,
        }
    }

    fn as_state(&self) -> FinAdvState {
        match self {
            FinVal::State(s) => s.clone(),
            _ => FinAdvState::default(),
        }
    }

    fn extract_leaked_scalar(&self) -> Option<u128> {
        match self {
            FinVal::Nat(n) => Some(*n),
            FinVal::Pair(a, b) => a
                .extract_leaked_scalar()
                .or_else(|| b.extract_leaked_scalar()),
            _ => None,
        }
    }

    fn extract_group(&self, q: u64) -> Option<u64> {
        match self {
            FinVal::Group(g) => Some(*g % q),
            FinVal::Pair(a, b) => a.extract_group(q).or_else(|| b.extract_group(q)),
            _ => None,
        }
    }
}

fn eval_expr_fin(q: u64, expr: &CoreExpr, env: &BTreeMap<String, FinVal>) -> FinVal {
    let q128 = q as u128;
    match expr {
        CoreExpr::Var(v) => env.get(v).cloned().unwrap_or(FinVal::Nat(0)),
        CoreExpr::BoolLit(b) => FinVal::Bool(*b),
        CoreExpr::NatLit(n) => FinVal::Nat(*n as u128),
        CoreExpr::AdvInit => FinVal::State(FinAdvState::default()),
        CoreExpr::GGen => FinVal::Group(1 % q),
        CoreExpr::GExp(e) => {
            let x = eval_expr_fin(q, e, env).as_nat();
            FinVal::Group((x % q128) as u64)
        }
        CoreExpr::GMul(a, b) => {
            let va = eval_expr_fin(q, a, env).as_group(q) as u128;
            let vb = eval_expr_fin(q, b, env).as_group(q) as u128;
            FinVal::Group(((va + vb) % q128) as u64)
        }
        CoreExpr::GPow(a, b) => {
            let va = eval_expr_fin(q, a, env).as_group(q) as u128;
            let vb = eval_expr_fin(q, b, env).as_nat();
            FinVal::Group(((va.saturating_mul(vb % q128)) % q128) as u64)
        }
        CoreExpr::GInv(a) => {
            let va = eval_expr_fin(q, a, env).as_group(q) % q;
            FinVal::Group((q - va) % q)
        }
        CoreExpr::NatAdd(a, b) => {
            let va = eval_expr_fin(q, a, env).as_nat();
            let vb = eval_expr_fin(q, b, env).as_nat();
            FinVal::Nat(va.saturating_add(vb))
        }
        CoreExpr::NatMul(a, b) => {
            let va = eval_expr_fin(q, a, env).as_nat();
            let vb = eval_expr_fin(q, b, env).as_nat();
            FinVal::Nat(va.saturating_mul(vb))
        }
        CoreExpr::Pair(a, b) => FinVal::Pair(
            Box::new(eval_expr_fin(q, a, env)),
            Box::new(eval_expr_fin(q, b, env)),
        ),
        CoreExpr::Fst(p) => match eval_expr_fin(q, p, env) {
            FinVal::Pair(a, _) => *a,
            _ => FinVal::Nat(0),
        },
        CoreExpr::Snd(p) => match eval_expr_fin(q, p, env) {
            FinVal::Pair(_, b) => *b,
            _ => FinVal::Nat(0),
        },
        CoreExpr::Ite(c, t, f) => {
            if eval_expr_fin(q, c, env).as_bool() {
                eval_expr_fin(q, t, env)
            } else {
                eval_expr_fin(q, f, env)
            }
        }
        CoreExpr::EqBool(a, b) => {
            FinVal::Bool(eval_expr_fin(q, a, env).as_bool() == eval_expr_fin(q, b, env).as_bool())
        }
        CoreExpr::EqGroup(a, b) => FinVal::Bool(
            eval_expr_fin(q, a, env).as_group(q) == eval_expr_fin(q, b, env).as_group(q),
        ),
        CoreExpr::WrongOp { .. } => FinVal::Nat(0),
    }
}

fn run_adv_choose(
    q: u64,
    strategy: &FinAdvStrategy,
    st_in: &FinVal,
    arg: &FinVal,
    coin: u64,
) -> (u64, u64, FinAdvState) {
    let mut st = st_in.as_state();
    st.seen_pk = arg.extract_group(q);
    st.leaked_scalar = arg.extract_leaked_scalar();
    st.last_coin = coin;
    match strategy {
        FinAdvStrategy::MaskDropDistinguisher
        | FinAdvStrategy::CiphertextMatchDistinguisher
        | FinAdvStrategy::KeyRecoveryDistinguisher => (0, 1 % q, st),
        FinAdvStrategy::DeterministicConstant { m0, m1, .. } => (*m0 % q, *m1 % q, st),
    }
}

fn run_adv_guess(
    q: u64,
    strategy: &FinAdvStrategy,
    st_in: &FinVal,
    c1: u64,
    c2: u64,
) -> (bool, FinAdvState) {
    let st = st_in.as_state();
    let one = 1 % q;
    let guess = match strategy {
        FinAdvStrategy::MaskDropDistinguisher => c2 == one,
        FinAdvStrategy::CiphertextMatchDistinguisher => {
            let expected = ((c1 as u128 + one as u128) % q as u128) as u64;
            c2 == expected
        }
        FinAdvStrategy::KeyRecoveryDistinguisher => {
            if let Some(sk) = st.leaked_scalar {
                let q128 = q as u128;
                let mask = ((sk % q128) * (c1 as u128)) % q128;
                let dec = ((c2 as u128 + q128 - mask) % q128) as u64;
                dec == one
            } else if let Some(pk) = st.seen_pk {
                let expected = ((pk as u128 + one as u128) % q as u128) as u64;
                c2 == expected
            } else {
                c2 == one
            }
        }
        FinAdvStrategy::DeterministicConstant { guess_if_c2, .. } => c2 == (*guess_if_c2 % q),
    };
    (guess, st)
}

fn eval_stmts_fin(
    q: u64,
    adv: &FinAdversary,
    stmts: &[CoreStmt],
    env: &mut BTreeMap<String, FinVal>,
    budget: &mut u128,
) -> Result<(u128, u128), String> {
    let Some((first, rest)) = stmts.split_first() else {
        if *budget == 0 {
            return Err("exact finite-group evaluation budget exceeded".to_string());
        }
        *budget -= 1;
        return Ok((0, 1));
    };

    match first {
        CoreStmt::SampleScalar { var } => {
            let mut wins = 0u128;
            let mut total = 0u128;
            let prev = env.get(var).cloned();
            for v in 0..q {
                env.insert(var.clone(), FinVal::Nat(v as u128));
                let (w, t) = eval_stmts_fin(q, adv, rest, env, budget)?;
                wins += w;
                total += t;
            }
            match prev {
                Some(old) => {
                    env.insert(var.clone(), old);
                }
                None => {
                    env.remove(var);
                }
            }
            Ok((wins, total))
        }
        CoreStmt::SampleBool { var } => {
            let mut wins = 0u128;
            let mut total = 0u128;
            let prev = env.get(var).cloned();
            for b in [false, true] {
                env.insert(var.clone(), FinVal::Bool(b));
                let (w, t) = eval_stmts_fin(q, adv, rest, env, budget)?;
                wins += w;
                total += t;
            }
            match prev {
                Some(old) => {
                    env.insert(var.clone(), old);
                }
                None => {
                    env.remove(var);
                }
            }
            Ok((wins, total))
        }
        CoreStmt::LetBind { var, expr } => {
            let val = eval_expr_fin(q, expr, env);
            let prev = env.insert(var.clone(), val);
            let res = eval_stmts_fin(q, adv, rest, env, budget);
            match prev {
                Some(old) => {
                    env.insert(var.clone(), old);
                }
                None => {
                    env.remove(var);
                }
            }
            res
        }
        CoreStmt::AdvChoose {
            m0,
            m1,
            st_out,
            st_in,
            arg,
        } => {
            let st_val = eval_expr_fin(q, st_in, env);
            let arg_val = eval_expr_fin(q, arg, env);
            let mut wins = 0u128;
            let mut total = 0u128;
            for coin in 0..adv.coins {
                let (vm0, vm1, vst) = run_adv_choose(q, &adv.strategy, &st_val, &arg_val, coin);
                let prev_m0 = env.insert(m0.clone(), FinVal::Group(vm0));
                let prev_m1 = env.insert(m1.clone(), FinVal::Group(vm1));
                let prev_st = env.insert(st_out.clone(), FinVal::State(vst));
                let step_res = eval_stmts_fin(q, adv, rest, env, budget);
                match prev_st {
                    Some(old) => {
                        env.insert(st_out.clone(), old);
                    }
                    None => {
                        env.remove(st_out);
                    }
                }
                match prev_m1 {
                    Some(old) => {
                        env.insert(m1.clone(), old);
                    }
                    None => {
                        env.remove(m1);
                    }
                }
                match prev_m0 {
                    Some(old) => {
                        env.insert(m0.clone(), old);
                    }
                    None => {
                        env.remove(m0);
                    }
                }
                let (w, t) = step_res?;
                wins += w;
                total += t;
            }
            Ok((wins, total))
        }
        CoreStmt::AdvGuess {
            out,
            st_out,
            st_in,
            c1,
            c2,
        } => {
            let st_val = eval_expr_fin(q, st_in, env);
            let vc1 = eval_expr_fin(q, c1, env).as_group(q);
            let vc2 = eval_expr_fin(q, c2, env).as_group(q);
            let mut wins = 0u128;
            let mut total = 0u128;
            for _coin in 0..adv.coins {
                let (guess_b, vst) = run_adv_guess(q, &adv.strategy, &st_val, vc1, vc2);
                let prev_out = env.insert(out.clone(), FinVal::Bool(guess_b));
                let prev_st = env.insert(st_out.clone(), FinVal::State(vst));
                let step_res = eval_stmts_fin(q, adv, rest, env, budget);
                match prev_st {
                    Some(old) => {
                        env.insert(st_out.clone(), old);
                    }
                    None => {
                        env.remove(st_out);
                    }
                }
                match prev_out {
                    Some(old) => {
                        env.insert(out.clone(), old);
                    }
                    None => {
                        env.remove(out);
                    }
                }
                let (w, t) = step_res?;
                wins += w;
                total += t;
            }
            Ok((wins, total))
        }
        CoreStmt::ReturnBool { expr } => {
            if *budget == 0 {
                return Err("exact finite-group evaluation budget exceeded".to_string());
            }
            *budget -= 1;
            let won = eval_expr_fin(q, expr, env).as_bool();
            Ok((u128::from(won), 1))
        }
    }
}

/// Exact finite-group evaluator over `Fin q` additive group (matching `CoreV3.lean`'s `finGroup q`),
/// returning `Ok((wins, total_outcomes))` or `Err` if `q == 0`, `adv.coins == 0`, or `max_evals` is exceeded.
pub fn eval_prog_fin_rust_with_budget(
    q: u64,
    adv: &FinAdversary,
    prog: &CoreProg,
    max_evals: u128,
) -> Result<(u128, u128), String> {
    if q == 0 {
        return Err("group order q must be >= 1".to_string());
    }
    if adv.coins == 0 {
        return Err("adversary coins must be >= 1".to_string());
    }
    let mut env = BTreeMap::new();
    let mut budget = max_evals;
    eval_stmts_fin(q, adv, prog, &mut env, &mut budget)
}

/// Exact finite-group evaluator over `Fin q` additive group using `DEFAULT_FIN_EVAL_BUDGET`
/// (`2_000_000`). Returns `(wins, total_outcomes)`, or `(0, 0)` if invalid/over-budget.
pub fn eval_prog_fin_rust(q: u64, adv: &FinAdversary, prog: &CoreProg) -> (u128, u128) {
    eval_prog_fin_rust_with_budget(q, adv, prog, DEFAULT_FIN_EVAL_BUDGET).unwrap_or((0, 0))
}

/// Single exact small-instance evaluation point on an advantage curve.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AdvantagePoint {
    pub q: u64,
    pub wins: u128,
    pub total: u128,
    pub advantage: f64,
}

/// Advantage curve report across increasing group orders `qs` for the strongest built-in adversary.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AdvantageCurveReport {
    pub adversary: String,
    pub points: Vec<AdvantagePoint>,
    pub non_shrinking_attack: bool,
}

/// Run the built-in strategy adversaries on `prog` across `qs` (e.g. `&[5, 11, 23]`),
/// pick the strongest adversary at the largest `q`, and set `non_shrinking_attack = true`
/// iff its advantage remains `>= 0.25` at the largest `q`.
pub fn compute_advantage_curve(prog: &CoreProg, qs: &[u64]) -> AdvantageCurveReport {
    let adversaries = [
        FinAdversary {
            name: "mask_drop_distinguisher".to_string(),
            coins: 1,
            strategy: FinAdvStrategy::MaskDropDistinguisher,
        },
        FinAdversary {
            name: "ciphertext_match_distinguisher".to_string(),
            coins: 1,
            strategy: FinAdvStrategy::CiphertextMatchDistinguisher,
        },
        FinAdversary {
            name: "key_recovery_distinguisher".to_string(),
            coins: 1,
            strategy: FinAdvStrategy::KeyRecoveryDistinguisher,
        },
    ];

    let max_q = qs.iter().copied().max().unwrap_or(0);
    let mut best: Option<(f64, f64, AdvantageCurveReport)> = None;

    for adv in &adversaries {
        let mut points = Vec::with_capacity(qs.len());
        let mut adv_at_max_q = 0.0f64;
        let mut sum_adv = 0.0f64;

        for &q in qs {
            let (wins, total) = eval_prog_fin_rust(q, adv, prog);
            let advantage = if total == 0 {
                0.0
            } else {
                ((wins as f64) / (total as f64) - 0.5).abs()
            };
            if q == max_q {
                adv_at_max_q = advantage;
            }
            sum_adv += advantage;
            points.push(AdvantagePoint {
                q,
                wins,
                total,
                advantage,
            });
        }

        let report = AdvantageCurveReport {
            adversary: adv.name.clone(),
            points,
            non_shrinking_attack: !qs.is_empty() && adv_at_max_q >= 0.25,
        };

        let is_better = match &best {
            None => true,
            Some((best_max, best_sum, _)) => {
                adv_at_max_q > *best_max + 1e-12
                    || ((adv_at_max_q - *best_max).abs() <= 1e-12 && sum_adv > *best_sum + 1e-12)
            }
        };
        if is_better {
            best = Some((adv_at_max_q, sum_adv, report));
        }
    }

    best.map(|(_, _, r)| r).unwrap_or(AdvantageCurveReport {
        adversary: "none".to_string(),
        points: Vec::new(),
        non_shrinking_attack: false,
    })
}

// ============================================================================
// 7. Standalone Lean 4 V3 Module Emitter (`emit_lean_v3_check_module`)
// ============================================================================

/// Sanitize untrusted metadata before interpolation into a Lean 4 block comment.
/// Strips nested comment openers/closers (`/-`, `-/`) so a crafted theorem/instance name
/// cannot close the generated comment and inject Lean commands before `#print axioms`.
pub(crate) fn sanitize_lean_block_comment_field(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '/' && chars.peek() == Some(&'-') {
            out.push_str("/ -");
            chars.next();
        } else if ch == '-' && chars.peek() == Some(&'/') {
            out.push_str("- /");
            chars.next();
        } else if ch == '\n' || ch == '\r' {
            out.push(' ');
        } else {
            out.push(ch);
        }
    }
    out
}

fn lean_quote(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn emit_lean_expr(e: &CoreExpr) -> String {
    match e {
        CoreExpr::Var(v) => format!("(.var {})", lean_quote(v)),
        CoreExpr::BoolLit(b) => format!("(.boolLit {})", if *b { "true" } else { "false" }),
        CoreExpr::NatLit(n) => format!("(.natLit {})", n),
        CoreExpr::AdvInit => ".advInit".to_string(),
        CoreExpr::GGen => ".gGen".to_string(),
        CoreExpr::GExp(a) => format!("(.gExp {})", emit_lean_expr(a)),
        CoreExpr::GMul(a, b) => format!("(.gMul {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CoreExpr::GPow(a, b) => format!("(.gPow {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CoreExpr::GInv(a) => format!("(.gInv {})", emit_lean_expr(a)),
        CoreExpr::NatAdd(a, b) => format!("(.natAdd {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CoreExpr::NatMul(a, b) => format!("(.natMul {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CoreExpr::Pair(a, b) => format!("(.pair {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CoreExpr::Fst(a) => format!("(.fst {})", emit_lean_expr(a)),
        CoreExpr::Snd(a) => format!("(.snd {})", emit_lean_expr(a)),
        CoreExpr::Ite(c, t, f) => format!(
            "(.ite {} {} {})",
            emit_lean_expr(c),
            emit_lean_expr(t),
            emit_lean_expr(f)
        ),
        CoreExpr::EqBool(a, b) => format!("(.eqBool {} {})", emit_lean_expr(a), emit_lean_expr(b)),
        CoreExpr::EqGroup(a, b) => {
            format!("(.eqGroup {} {})", emit_lean_expr(a), emit_lean_expr(b))
        }
        CoreExpr::WrongOp { tag, args } => {
            let emitted_args: Vec<String> = args.iter().map(emit_lean_expr).collect();
            format!(
                "(.wrongOp {} [{}])",
                lean_quote(tag),
                emitted_args.join(", ")
            )
        }
    }
}

fn emit_lean_stmt(s: &CoreStmt) -> String {
    match s {
        CoreStmt::SampleScalar { var } => format!(".sampleScalar {}", lean_quote(var)),
        CoreStmt::SampleBool { var } => format!(".sampleBool {}", lean_quote(var)),
        CoreStmt::LetBind { var, expr } => {
            format!(".letBind {} {}", lean_quote(var), emit_lean_expr(expr))
        }
        CoreStmt::AdvChoose {
            m0,
            m1,
            st_out,
            st_in,
            arg,
        } => format!(
            ".advChoose {} {} {} {} {}",
            lean_quote(m0),
            lean_quote(m1),
            lean_quote(st_out),
            emit_lean_expr(st_in),
            emit_lean_expr(arg)
        ),
        CoreStmt::AdvGuess {
            out,
            st_out,
            st_in,
            c1,
            c2,
        } => format!(
            ".advGuess {} {} {} {} {}",
            lean_quote(out),
            lean_quote(st_out),
            emit_lean_expr(st_in),
            emit_lean_expr(c1),
            emit_lean_expr(c2)
        ),
        CoreStmt::ReturnBool { expr } => format!(".returnBool {}", emit_lean_expr(expr)),
    }
}

fn emit_lean_alg_rule(rule: AlgRule) -> &'static str {
    match rule {
        AlgRule::GenPowToExp => ".genPowToExp",
        AlgRule::PowExp => ".powExp",
        AlgRule::MulExp => ".mulExp",
        AlgRule::FstPair => ".fstPair",
        AlgRule::SndPair => ".sndPair",
        AlgRule::GMulComm => ".gMulComm",
        AlgRule::NatMulComm => ".natMulComm",
        AlgRule::EqBoolComm => ".eqBoolComm",
    }
}

fn emit_lean_step(step: &CoreStepV3) -> String {
    match step {
        CoreStepV3::AlphaRename { stmt_idx, new_name } => {
            format!(".alphaRename {} {}", stmt_idx, lean_quote(new_name))
        }
        CoreStepV3::InlineLet { stmt_idx } => format!(".inlineLet {}", stmt_idx),
        CoreStepV3::DropDeadLet { stmt_idx } => format!(".dropDeadLet {}", stmt_idx),
        CoreStepV3::RewriteExprAt { stmt_idx, rule } => {
            format!(".rewriteExprAt {} {}", stmt_idx, emit_lean_alg_rule(*rule))
        }
        CoreStepV3::SwapAdjacent { stmt_idx } => format!(".swapAdjacent {}", stmt_idx),
        CoreStepV3::UniformGroupMask {
            stmt_idx,
            mask_expr,
        } => format!(
            ".uniformGroupMask {} {}",
            stmt_idx,
            emit_lean_expr(mask_expr)
        ),
    }
}

fn emit_lean_prog(prog: &[CoreStmt]) -> String {
    if prog.is_empty() {
        return "[]".to_string();
    }
    let items: Vec<String> = prog
        .iter()
        .map(|s| format!("    {}", emit_lean_stmt(s)))
        .collect();
    format!("[\n{}\n  ]", items.join(",\n"))
}

fn emit_lean_steps(steps: &[CoreStepV3]) -> String {
    if steps.is_empty() {
        return "[]".to_string();
    }
    let items: Vec<String> = steps
        .iter()
        .map(|s| format!("    {}", emit_lean_step(s)))
        .collect();
    format!("[\n{}\n  ]", items.join(",\n"))
}

/// Emit a standalone Lean 4 module importing `ProofOven.Kernel.CoreV3`, defining
/// `def cert : ReductionCertV3 := ...`, proving `cert_valid` by `decide` and deriving
/// `security_theorem` via `checkReductionCertV3_sound`, followed by `#print axioms security_theorem`.
pub fn emit_lean_v3_check_module(cert: &ProofCertificateV3) -> String {
    let trusted_line = cert
        .trusted_instance
        .as_deref()
        .unwrap_or("none (abstract cyclic group)");
    let mut out = String::new();
    let theorem_name = sanitize_lean_block_comment_field(&cert.theorem_name);
    let scheme_name = sanitize_lean_block_comment_field(&cert.scheme_name);
    let notion_name = sanitize_lean_block_comment_field(&cert.notion_name);
    let assumption_name = sanitize_lean_block_comment_field(&cert.assumption_name);
    let reduction_name = sanitize_lean_block_comment_field(&cert.reduction_name);
    let core_blake3 = sanitize_lean_block_comment_field(&cert.core_blake3);
    let cost_summary = sanitize_lean_block_comment_field(&cert.cost_summary);
    let trusted_line = sanitize_lean_block_comment_field(trusted_line);
    out.push_str("/-\n");
    out.push_str("  Generated by proofoven-certcheck::core_v3::emit_lean_v3_check_module\n");
    out.push_str(&format!(
        "  Theorem: {} ({} is {} assuming {} via {})\n",
        theorem_name,
        scheme_name,
        notion_name,
        assumption_name,
        reduction_name
    ));
    out.push_str(&format!("  Core BLAKE3: {}\n", core_blake3));
    out.push_str(&format!("  Cost: {}\n", cost_summary));
    out.push_str(&format!("  Trusted instance: {}\n", trusted_line));
    out.push_str("-/\n\n");
    out.push_str("import ProofOven.Kernel.CoreV3\n\n");
    out.push_str("open ProofOven.Kernel.CoreV3\n\n");
    out.push_str("def cert : ReductionCertV3 := {\n");
    out.push_str(&format!("  schemaVersion := {},\n", cert.schema_version));
    out.push_str(&format!(
        "  theoremName := {},\n",
        lean_quote(&cert.theorem_name)
    ));
    out.push_str(&format!(
        "  schemeName := {},\n",
        lean_quote(&cert.scheme_name)
    ));
    out.push_str(&format!(
        "  notionName := {},\n",
        lean_quote(&cert.notion_name)
    ));
    out.push_str(&format!(
        "  assumptionName := {},\n",
        lean_quote(&cert.assumption_name)
    ));
    out.push_str(&format!(
        "  reductionName := {},\n",
        lean_quote(&cert.reduction_name)
    ));
    out.push_str(&format!(
        "  costSummary := {},\n",
        lean_quote(&cert.cost_summary)
    ));
    let lean_trusted = match &cert.trusted_instance {
        Some(inst) => format!("some {}", lean_quote(inst)),
        None => "none".to_string(),
    };
    out.push_str(&format!("  trustedInstance := {},\n", lean_trusted));
    out.push_str(&format!(
        "  realGame := {},\n",
        emit_lean_prog(&cert.real_game)
    ));
    out.push_str(&format!(
        "  ddhRealComposed := {},\n",
        emit_lean_prog(&cert.ddh_real_composed)
    ));
    out.push_str(&format!(
        "  ddhIdealComposed := {},\n",
        emit_lean_prog(&cert.ddh_ideal_composed)
    ));
    out.push_str(&format!(
        "  realSteps := {},\n",
        emit_lean_steps(&cert.real_steps)
    ));
    out.push_str(&format!(
        "  idealSteps := {},\n",
        emit_lean_steps(&cert.ideal_steps)
    ));
    out.push_str(&format!(
        "  coreDigest := {}\n",
        lean_quote(&cert.core_blake3)
    ));
    out.push_str("}\n\n");
    out.push_str("theorem cert_valid : checkReductionCertV3 cert = true := by decide\n\n");
    out.push_str(
        "theorem security_theorem (Γ : CycGroup) (A : CoreAdversary Γ) :\n  \
         evalProg Γ A emptyEnv cert.realGame = evalProg Γ A emptyEnv cert.ddhRealComposed ∧\n  \
         2 * evalProg Γ A emptyEnv cert.ddhIdealComposed = totalOutcomes Γ A cert.ddhIdealComposed :=\n  \
         checkReductionCertV3_sound cert cert_valid Γ A\n\n",
    );
    out.push_str("#print axioms security_theorem\n");
    out
}
