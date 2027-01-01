//! Deep-embedded `CoreV3` AST, proof steps, certificate structures, and limits.

use super::digest::compute_cert_v3_blake3;
use serde::{Deserialize, Serialize};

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
// 2. ProofCertificateV3 and CertCheckResultV3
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
    pub(super) fn accept(
        core_blake3: String,
        real_steps_checked: usize,
        ideal_steps_checked: usize,
    ) -> Self {
        Self {
            accepted: true,
            core_blake3,
            real_steps_checked,
            ideal_steps_checked,
            error: None,
        }
    }

    pub(super) fn reject(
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
