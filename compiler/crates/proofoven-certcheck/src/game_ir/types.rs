use crate::crypto_expr::{CryptoExpr, CryptoExprStep};
use serde::{Deserialize, Serialize};

fn is_loop_bound_ident(s: &str) -> bool {
    let mut bytes = s.bytes();
    let Some(first) = bytes.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == b'_')
        && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

/// If `bound_expr` (trimmed) is a symbolic identifier (not a numeric literal), return `Some(ident)`
/// so `stmt_reads`, `collect_stmts_all_vars`, `callee_is_closed`, and `rename_var_in_stmts` track it (`RT3-2-2`).
pub(super) fn loop_bound_var(bound_expr: &str) -> Option<&str> {
    let t = bound_expr.trim();
    if is_loop_bound_ident(t) {
        Some(t)
    } else {
        None
    }
}

/// Validate `GameStmt::Loop` `bound_expr` ↔ `bound_val` consistency (`RT3-2-2`),
/// mirroring `GameIr.isValidLoopBound` 1-to-1.
pub(super) fn is_valid_loop_bound(bound_expr: &str, bound_val: u64) -> bool {
    let t = bound_expr.trim();
    if t.is_empty() {
        return false;
    }
    if t.bytes().all(|b| b.is_ascii_digit()) {
        // Pure non-negative ASCII decimal literal: must parse equal to `bound_val`.
        return t.parse::<u64>().ok() == Some(bound_val);
    }
    is_loop_bound_ident(t)
}

/// Maximum supported exponent `n` for exact `2^n` rational denominators (`<= 1024`).
pub const MAX_POW2_BITS: u64 = 1024;

/// Maximum loop iteration count permitted for explicit `PrhlStep::LoopUnroll`.
pub const MAX_LOOP_UNROLL: u64 = 16;

/// Uniform sampling domain in `GameIr`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Domain {
    Bits { n: u64 },
    Fin { q: u64 },
    Group { name: String, order_bits: u64 },
    Named { name: String, card: u64 },
}

impl Domain {
    /// Returns `true` iff this sampling domain is non-empty and within kernel limits.
    pub fn is_valid(&self) -> bool {
        match self {
            Domain::Bits { n } => *n > 0 && *n <= MAX_POW2_BITS,
            Domain::Fin { q } => *q > 0,
            Domain::Group { name, order_bits } => {
                !name.trim().is_empty() && *order_bits > 0 && *order_bits <= MAX_POW2_BITS
            }
            Domain::Named { name, card } => !name.trim().is_empty() && *card > 0,
        }
    }
}

/// Deep-embedded imperative probabilistic game statement mirroring `ProofOven.Kernel.GameStmt`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum GameStmt {
    Assign {
        var: String,
        expr: CryptoExpr,
    },
    Sample {
        var: String,
        domain: Domain,
    },
    If {
        cond: CryptoExpr,
        #[serde(default)]
        then_stmts: Vec<GameStmt>,
        #[serde(default)]
        else_stmts: Vec<GameStmt>,
    },
    Loop {
        bound_expr: String,
        bound_val: u64,
        idx_var: String,
        #[serde(default)]
        body: Vec<GameStmt>,
    },
    OracleCall {
        dst: String,
        oracle_name: String,
        #[serde(default)]
        args: Vec<CryptoExpr>,
    },
    AdvCall {
        dst: String,
        adv_id: String,
        #[serde(default)]
        args: Vec<CryptoExpr>,
        #[serde(default)]
        read_state: Vec<String>,
        #[serde(default)]
        write_state: Vec<String>,
    },
    /// Strictly monotonic bad-event flag setter (`false -> true` only).
    SetFlag {
        bad_flag: String,
    },
    Return {
        expr: CryptoExpr,
    },
}

/// Deep-embedded cryptographic game definition mirroring `ProofOven.Kernel.GameIr`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GameIr {
    pub name: String,
    #[serde(default)]
    pub params: Vec<String>,
    #[serde(default)]
    pub private_state: Vec<String>,
    #[serde(default)]
    pub stmts: Vec<GameStmt>,
}

/// Verified pRHL program-equivalence step mirroring `ProofOven.Kernel.PrhlStep`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum PrhlStep {
    AlphaRename {
        old_var: String,
        new_var: String,
    },
    DeadAssignElim {
        stmt_idx: usize,
    },
    SwapIndependent {
        stmt_idx: usize,
    },
    BijectiveSample {
        stmt_idx: usize,
        var: String,
        param_var: String,
        fwd_expr: CryptoExpr,
        inv_expr: CryptoExpr,
        #[serde(default)]
        fwd_inv_steps: Vec<CryptoExprStep>,
        #[serde(default)]
        inv_fwd_steps: Vec<CryptoExprStep>,
    },
    ExprRewriteAt {
        stmt_idx: usize,
        expected_rhs: CryptoExpr,
        #[serde(default)]
        steps: Vec<CryptoExprStep>,
    },
    InlineCall {
        stmt_idx: usize,
        callee: GameIr,
    },
    LoopUnroll {
        stmt_idx: usize,
    },
    BranchCollapse {
        stmt_idx: usize,
    },
}
