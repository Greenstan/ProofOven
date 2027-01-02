use serde::{Deserialize, Serialize};

use super::deep_crypto::DeepCryptoExpr;

// ============================================================================
// 2. Canonical Game AST (`CanonExpr`, `CanonStmt`, `CanonGame`)
// ============================================================================

/// Canonicalized pure/cryptographic expression AST with total ordering for deterministic sorting.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum CanonExpr {
    Int(i128),
    Bool(bool),
    Str(String),
    Var(String),
    Unary {
        op: CanonUnaryOp,
        expr: Box<CanonExpr>,
    },
    Binary {
        op: CanonBinOp,
        lhs: Box<CanonExpr>,
        rhs: Box<CanonExpr>,
    },
    Call {
        callee: String,
        args: Vec<CanonExpr>,
    },
    Tuple(Vec<CanonExpr>),
    IfExpr {
        cond: Box<CanonExpr>,
        then_expr: Box<CanonExpr>,
        else_expr: Box<CanonExpr>,
    },
    Lambda {
        params: Vec<String>,
        body: Box<CanonExpr>,
    },
    /// Assignment statement inside a lowered `Stmt::Match` arm (typed replacement for `__arm_assign_<var>`).
    MatchArmAssign {
        target: String,
        value: Box<CanonExpr>,
    },
    /// Statement-level `match` preserved as an effectful expression node (typed replacement for `__stmt_match`).
    StmtMatch {
        scrutinee: Box<CanonExpr>,
        arms: Vec<CanonExpr>,
    },
    /// Opaque sentinel emitted when branch-mutation threading hits the nesting depth cutoff
    /// (typed replacement for `$branch_depth_cutoff_{depth}$`).
    BranchDepthCutoff {
        depth: usize,
        captured: Vec<CanonExpr>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum CanonUnaryOp {
    Neg,
    BitNot,
    Not,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum CanonBinOp {
    Pow,
    Mul,
    Div,
    Mod,
    Add,
    Sub,
    RotL,
    RotR,
    Shl,
    Shr,
    Concat,
    BitAnd,
    Xor,
    BitOr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Other,
}

impl CanonBinOp {
    pub(super) fn is_commutative(self) -> bool {
        matches!(
            self,
            CanonBinOp::Add
                | CanonBinOp::Mul
                | CanonBinOp::Xor
                | CanonBinOp::BitAnd
                | CanonBinOp::BitOr
                | CanonBinOp::Eq
                | CanonBinOp::Ne
                | CanonBinOp::And
                | CanonBinOp::Or
        )
    }
}

/// Canonicalized game statement AST.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum CanonStmt {
    Assign {
        var: String,
        rhs: CanonExpr,
    },
    Sample {
        var: String,
        dist: CanonExpr,
    },
    /// Effectful randomized/adversary/oracle call (`x <- f(...)`): NEVER CSE'd, reordered, or dead-eliminated.
    Recv {
        var: String,
        source: CanonExpr,
    },
    Return(Option<CanonExpr>),
    Verify {
        cond: CanonExpr,
        abort_msg: Option<String>,
    },
    If {
        cond: CanonExpr,
        then_branch: Vec<CanonStmt>,
        else_branch: Vec<CanonStmt>,
    },
    For {
        var: String,
        iter: CanonExpr,
        body: Vec<CanonStmt>,
    },
    While {
        cond: CanonExpr,
        expected_iters: Option<CanonExpr>,
        body: Vec<CanonStmt>,
    },
    Send {
        to: String,
        msg: CanonExpr,
    },
    /// Effectful post-loop state barrier rebinding a loop-mutated variable so subsequent
    /// statements never read the stale pre-loop binding.
    LoopBarrier {
        var: String,
        prev_var: String,
        indexed: bool,
        dep: CanonExpr,
    },
    EffectExpr(CanonExpr),
}

/// A canonicalized `.oven` game along with its lowered deep `CryptoExpr`, BLAKE3 digest,
/// and observable lowering-budget status.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CanonGame {
    pub name: String,
    pub stmts: Vec<CanonStmt>,
    pub crypto_expr: DeepCryptoExpr,
    pub digest: String,
    #[serde(default)]
    pub budget_exhausted: bool,
    #[serde(default)]
    pub budget_reason: Option<String>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct LowerBudget {
    pub(super) exhausted: bool,
    pub(super) reason: Option<String>,
}

impl LowerBudget {
    pub(super) fn record_branch_depth_cutoff(&mut self, depth: usize) {
        if !self.exhausted {
            self.exhausted = true;
            self.reason = Some(format!("branch nesting depth cutoff ({depth})"));
        }
    }
}

/// Returns `true` when `callee` is one of the remaining compiler-internal `CanonExpr::Call` tags
/// (so variable/callee/inlining walkers never mistake internal heads for user identifiers).
pub(super) fn is_internal_canon_callee(callee: &str) -> bool {
    let base = callee
        .split_once("$eff_")
        .map(|(b, _)| b)
        .unwrap_or(callee);
    matches!(
        base,
        "$float"
            | "$apply"
            | "$index"
            | "$none"
            | "$slice"
            | "$slice_inc"
            | "$list"
            | "$set"
            | "$map"
            | "$list_comp"
            | "$set_comp"
            | "$sample_inline"
            | "$range"
            | "$range_inc"
            | "$card"
            | "$prob"
            | "$realizes"
            | "$indiff"
            | "$unit"
            | "$tbl_upd"
            | "$field_upd"
            | "$match_arm"
            | "$using_bind"
            | "$using_call"
            | "__pat_index"
    ) || base.starts_with("$field$")
        || base.starts_with("$method$")
        || base.starts_with("$named$")
        || base.starts_with("$proj$")
        || base.starts_with("$arm_")
        || base.starts_with("$loop_")
        || base.starts_with("$opaque_")
        || base.starts_with("__lambda_")
        || base.starts_with("__stmt_")
        || base.starts_with("__pat_ctor_")
        || base.starts_with("__pat_field_")
        || base.starts_with("__on_")
}

