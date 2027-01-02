use super::stmt::{Pattern, Stmt};
use super::types::{Param, Spanned};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CallArg {
    pub name: Option<String>,
    pub value: Spanned<Expr>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum UnaryOp {
    Neg,
    BitNot,
    Not,
    /// Postfix inverse operator `x^-1` / `f^-1` (Spec 13 D7 / Spec 14 SYN-23).
    Inv,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum BinOp {
    Pow,
    Mul,
    Div,
    Mod,
    ClMul,
    Add,
    Sub,
    RotL,
    RotR,
    Shl,
    Shr,
    Concat,
    Inter,
    Union,
    BitAnd,
    Xor,
    BitOr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    In,
    Indist,
    IndistComp,
    IndistStat,
    IndistPerf,
    /// Contextual `claim: S is N` scheme-notion satisfaction operator (Spec 15 D12).
    IsNotion,
    And,
    Or,
    Implies,
    Iff,
    Tensor,
    After,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum LambdaBody {
    Expr(Box<Spanned<Expr>>),
    Block(Vec<Spanned<Stmt>>),
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Expr {
    Int(i128),
    BigInt(String),
    Float(f64),
    Bool(bool),
    Str(String),
    Bits {
        raw: String,
        width: Option<usize>,
    },
    HexBytes(Vec<u8>),
    Ident(String),
    Unary {
        op: UnaryOp,
        expr: Box<Spanned<Expr>>,
    },
    Binary {
        op: BinOp,
        lhs: Box<Spanned<Expr>>,
        rhs: Box<Spanned<Expr>>,
    },
    Call {
        callee: Box<Spanned<Expr>>,
        using: Vec<(String, Spanned<Expr>)>,
        args: Vec<CallArg>,
    },
    Field {
        base: Box<Spanned<Expr>>,
        field: String,
    },
    Index {
        base: Box<Spanned<Expr>>,
        index: Box<Spanned<Expr>>,
    },
    Slice {
        base: Box<Spanned<Expr>>,
        start: Option<Box<Spanned<Expr>>>,
        end: Option<Box<Spanned<Expr>>>,
        #[serde(default)]
        inclusive: bool,
    },
    Range {
        start: Box<Spanned<Expr>>,
        end: Box<Spanned<Expr>>,
        inclusive: bool,
    },
    Tuple(Vec<Spanned<Expr>>),
    List(Vec<Spanned<Expr>>),
    Set(Vec<Spanned<Expr>>),
    Map(Vec<(Spanned<Expr>, Spanned<Expr>)>),
    ListComp {
        elem: Box<Spanned<Expr>>,
        var: Pattern,
        iter: Box<Spanned<Expr>>,
        filter: Option<Box<Spanned<Expr>>>,
    },
    SetComp {
        elem: Box<Spanned<Expr>>,
        var: Pattern,
        iter: Box<Spanned<Expr>>,
        filter: Option<Box<Spanned<Expr>>>,
    },
    Lambda {
        params: Vec<Param>,
        body: LambdaBody,
    },
    InlineSample(Box<Spanned<Expr>>),
    Card(Box<Spanned<Expr>>),
    IfExpr {
        cond: Box<Spanned<Expr>>,
        then_expr: Box<Spanned<Expr>>,
        else_expr: Box<Spanned<Expr>>,
    },
    Prob(Box<Spanned<Expr>>),
    Realizes {
        proto: Box<Spanned<Expr>>,
        func: Box<Spanned<Expr>>,
    },
    Indiff {
        construction: Box<Spanned<Expr>>,
        ideal: Box<Spanned<Expr>>,
        simulator: Option<Box<Spanned<Expr>>>,
    },
}
