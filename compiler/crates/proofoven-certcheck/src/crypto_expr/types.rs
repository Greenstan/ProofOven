use serde::{Deserialize, Serialize};
use std::fmt;

/// Symbolic or numeric constants in `CryptoExpr`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", content = "value", rename_all = "snake_case", deny_unknown_fields)]
pub enum CryptoConst {
    Zero,
    One,
    Id,
    Bot,
    AllOnes,
    Nat(u64),
    Sym(String),
}

/// Unary cryptographic, algebraic, MBA, oracle, frame, and game operators.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum CryptoUnOp {
    Neg,
    BvNeg,
    BvNot,
    GrpInv,
    Ntt,
    Intt,
    RoHash,
    SpongePad,
    MdChop,
    BlindHandle,
    ProjFst,
    ProjSnd,
}

/// Binary cryptographic, algebraic, MBA, oracle, frame, and game operators.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum CryptoBinOp {
    // Bitwise / MBA
    Xor,
    BvAnd,
    BvOr,
    BvAdd,
    BvSub,
    BvShl,
    BvShr,
    Rotl,
    Rotr,
    // Modular arithmetic
    ModAdd,
    ModSub,
    ModMul,
    // Group / Pairing / Homomorphic / Crypto
    Gmul,
    Gexp,
    Pairing,
    CtMul,
    Dec,
    TdpEval,
    TdpInv,
    PedersenCom,
    GlInnerProd,
    // Oracle / Frame / Package / Paradigm ops
    RoQuery,
    RoDomainSplit,
    PkgSeq,
    PkgPar,
    FrameSep,
    PresampleCommit,
    PresampleReprogram,
    RejectUnroll,
    HcoeffSplit,
    IndiffSim,
    AgmLinRep,
    AgmPairCheck,
    KzgOpen,
}

/// Deep-embedded cryptographic expression AST mirroring `ProofOven.Kernel.CryptoExpr`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "node", content = "data", rename_all = "snake_case", deny_unknown_fields)]
pub enum CryptoExpr {
    Var(String),
    Const(CryptoConst),
    UnOp(CryptoUnOp, Box<CryptoExpr>),
    BinOp(CryptoBinOp, Box<CryptoExpr>, Box<CryptoExpr>),
    LetBind(String, Box<CryptoExpr>, Box<CryptoExpr>),
    Sample(String, String, Box<CryptoExpr>),
    App(String, Vec<CryptoExpr>),
}

/// Typed subexpression path addressing a node inside a `CryptoExpr`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "step", content = "next", rename_all = "snake_case", deny_unknown_fields)]
pub enum ExprPath {
    Here,
    UnArg(Box<ExprPath>),
    BinL(Box<ExprPath>),
    BinR(Box<ExprPath>),
    LetVal(Box<ExprPath>),
    LetBody(Box<ExprPath>),
    SampleDist(Box<ExprPath>),
    SampleBody(Box<ExprPath>),
    AppArg(usize, Box<ExprPath>),
}

impl ExprPath {
    pub fn un_arg(next: ExprPath) -> Self {
        ExprPath::UnArg(Box::new(next))
    }
    pub fn bin_l(next: ExprPath) -> Self {
        ExprPath::BinL(Box::new(next))
    }
    pub fn bin_r(next: ExprPath) -> Self {
        ExprPath::BinR(Box::new(next))
    }
    pub fn let_val(next: ExprPath) -> Self {
        ExprPath::LetVal(Box::new(next))
    }
    pub fn let_body(next: ExprPath) -> Self {
        ExprPath::LetBody(Box::new(next))
    }
    pub fn sample_dist(next: ExprPath) -> Self {
        ExprPath::SampleDist(Box::new(next))
    }
    pub fn sample_body(next: ExprPath) -> Self {
        ExprPath::SampleBody(Box::new(next))
    }
    pub fn app_arg(idx: usize, next: ExprPath) -> Self {
        ExprPath::AppArg(idx, Box::new(next))
    }

    /// Depth of this path (number of traversal steps).
    pub fn depth(&self) -> usize {
        let mut cur = self;
        let mut d = 0usize;
        loop {
            match cur {
                ExprPath::Here => return d,
                ExprPath::UnArg(n)
                | ExprPath::BinL(n)
                | ExprPath::BinR(n)
                | ExprPath::LetVal(n)
                | ExprPath::LetBody(n)
                | ExprPath::SampleDist(n)
                | ExprPath::SampleBody(n)
                | ExprPath::AppArg(_, n) => {
                    d += 1;
                    cur = n;
                }
            }
        }
    }

    /// Convert Lean-style numeric index path (`List Nat`) into a typed `ExprPath` guided by `expr`.
    pub fn from_indices(indices: &[usize], expr: &CryptoExpr) -> Option<Self> {
        let Some((&first, rest)) = indices.split_first() else {
            return Some(ExprPath::Here);
        };
        match (first, expr) {
            (0, CryptoExpr::UnOp(_, e)) => {
                Some(ExprPath::un_arg(Self::from_indices(rest, e)?))
            }
            (0, CryptoExpr::BinOp(_, l, _)) => {
                Some(ExprPath::bin_l(Self::from_indices(rest, l)?))
            }
            (1, CryptoExpr::BinOp(_, _, r)) => {
                Some(ExprPath::bin_r(Self::from_indices(rest, r)?))
            }
            (0, CryptoExpr::LetBind(_, val, _)) => {
                Some(ExprPath::let_val(Self::from_indices(rest, val)?))
            }
            (1, CryptoExpr::LetBind(_, _, body)) => {
                Some(ExprPath::let_body(Self::from_indices(rest, body)?))
            }
            (0, CryptoExpr::Sample(_, _, body)) => {
                Some(ExprPath::sample_body(Self::from_indices(rest, body)?))
            }
            (idx, CryptoExpr::App(_, args)) => {
                let arg = args.get(idx)?;
                Some(ExprPath::app_arg(idx, Self::from_indices(rest, arg)?))
            }
            _ => None,
        }
    }

    /// Convert this typed `ExprPath` into Lean-style numeric index path (`List Nat`).
    pub fn to_indices(&self) -> Option<Vec<usize>> {
        let mut out = Vec::new();
        let mut cur = self;
        loop {
            match cur {
                ExprPath::Here => return Some(out),
                ExprPath::UnArg(n) => {
                    out.push(0);
                    cur = n;
                }
                ExprPath::BinL(n) => {
                    out.push(0);
                    cur = n;
                }
                ExprPath::BinR(n) => {
                    out.push(1);
                    cur = n;
                }
                ExprPath::LetVal(n) => {
                    out.push(0);
                    cur = n;
                }
                ExprPath::LetBody(n) => {
                    out.push(1);
                    cur = n;
                }
                ExprPath::SampleDist(_) => return None,
                ExprPath::SampleBody(n) => {
                    out.push(0);
                    cur = n;
                }
                ExprPath::AppArg(idx, n) => {
                    out.push(*idx);
                    cur = n;
                }
            }
        }
    }
}

/// Direction in which a rewrite rule is applied.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum RewriteDir {
    Forward,
    Backward,
}

/// Deep-embedded AST rewrite rule `(rule_id, lhs <=> rhs)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RewriteRule {
    pub rule_id: &'static str,
    pub lhs: CryptoExpr,
    pub rhs: CryptoExpr,
}

/// A single verified deep-embedded AST rewrite step inside a zero-TCB proof trace.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CryptoExprStep {
    pub rule_id: String,
    pub dir: RewriteDir,
    pub path: ExprPath,
}

/// Error returned when an expression violates depth or node-count resource bounds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExprLimitError {
    DepthExceeded { depth: usize, max_depth: usize },
    NodesExceeded { nodes: usize, max_nodes: usize },
}

impl fmt::Display for ExprLimitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ExprLimitError::DepthExceeded { depth, max_depth } => {
                write!(f, "expression depth {depth} exceeds limit {max_depth}")
            }
            ExprLimitError::NodesExceeded { nodes, max_nodes } => {
                write!(f, "expression node count {nodes} exceeds limit {max_nodes}")
            }
        }
    }
}

impl std::error::Error for ExprLimitError {}

/// Error returned when replaying a `CryptoExpr` rewrite trace.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReplayError {
    LimitExceeded(ExprLimitError),
    UnknownRule { step_index: usize, rule_id: String },
    RuleApplicationFailed { step_index: usize, rule_id: String },
    FinalExprMismatch,
}

impl fmt::Display for ReplayError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ReplayError::LimitExceeded(e) => write!(f, "{e}"),
            ReplayError::UnknownRule {
                step_index,
                rule_id,
            } => write!(f, "step {step_index}: unknown rewrite rule `{rule_id}`"),
            ReplayError::RuleApplicationFailed {
                step_index,
                rule_id,
            } => write!(
                f,
                "step {step_index}: rule `{rule_id}` failed to apply at path or violated capture-avoidance"
            ),
            ReplayError::FinalExprMismatch => {
                write!(f, "replayed expression does not equal target rhs")
            }
        }
    }
}

impl std::error::Error for ReplayError {}
