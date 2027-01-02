use super::expr::{CallArg, Expr};
use super::types::{Spanned, TypeExpr};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum InputBindKind {
    Exact(Spanned<Expr>),
    Random {
        dist: Spanned<Expr>,
        constraint: Option<Spanned<Expr>>,
    },
    Generator(Spanned<Expr>),
    Coins {
        label: String,
        round: Option<Spanned<Expr>>,
        value: Spanned<Expr>,
    },
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct InputBind {
    pub target: Vec<String>,
    pub index: Option<Spanned<Expr>>,
    pub kind: InputBindKind,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AttackBlock {
    pub name: String,
    #[serde(default)]
    pub body: Vec<Spanned<Stmt>>,
    #[serde(default)]
    pub handlers: Vec<AttackHandler>,
}

/// Structured scenario attack handler (`on msg(from = A, round = 2) as cap:`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AttackHandler {
    pub trigger: String,
    pub args: Vec<CallArg>,
    pub capture: Option<String>,
    pub body: Vec<AttackAction>,
}

/// Interception / corruption action inside an attack handler.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum AttackAction {
    Forward { value: Spanned<Expr> },
    Drop { value: Spanned<Expr> },
    Inject { value: Spanned<Expr>, args: Vec<CallArg> },
    Stmt(Spanned<Stmt>),
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum ProtoStmt {
    State(Vec<(String, Spanned<Expr>)>),
    ManualRound {
        round_num: u64,
        body: Vec<Spanned<ProtoStmt>>,
    },
    LoopRound {
        var: String,
        range: Spanned<Expr>,
        body: Vec<Spanned<ProtoStmt>>,
    },
    Phase {
        name: String,
        body: Vec<Spanned<ProtoStmt>>,
    },
    PartyBlock {
        party: String,
        body: Vec<Spanned<Stmt>>,
    },
    SendArrow {
        from: String,
        to: String,
        msg: Spanned<Expr>,
    },
    OnHandler {
        trigger: String,
        args: Vec<Spanned<Expr>>,
        guard: Option<Spanned<Expr>>,
        body: Vec<Spanned<Stmt>>,
    },
    Stmt(Stmt),
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum PlaceStep {
    Index(Box<Spanned<Expr>>),
    Field(String),
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Pattern {
    Ident(String),
    Wildcard,
    Tuple(Vec<Pattern>),
    Index { base: String, index: Box<Spanned<Expr>> },
    Field { base: String, field: String },
    Place { root: String, steps: Vec<PlaceStep> },
    Literal(Box<Spanned<Expr>>),
    Constructor { name: String, args: Vec<Pattern> },
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Stmt {
    Assign {
        pattern: Pattern,
        ty: Option<TypeExpr>,
        value: Spanned<Expr>,
    },
    Sample {
        pattern: Pattern,
        #[serde(default)]
        ty: Option<TypeExpr>,
        dist: Spanned<Expr>,
    },
    Recv {
        pattern: Pattern,
        #[serde(default)]
        ty: Option<TypeExpr>,
        source: Spanned<Expr>,
        #[serde(default)]
        from_recv: bool,
    },
    Verify {
        cond: Spanned<Expr>,
        abort_msg: Option<String>,
    },
    Assert {
        cond: Spanned<Expr>,
        msg: Option<String>,
    },
    Print(Vec<Spanned<Expr>>),
    Log(Vec<Spanned<Expr>>),
    Output(Spanned<Expr>),
    Deliver {
        party: String,
        msg: Spanned<Expr>,
    },
    Leak(Vec<CallArg>),
    Send {
        msg: Spanned<Expr>,
        to: String,
    },
    Yield(Spanned<Expr>),
    Return(Option<Spanned<Expr>>),
    Abort(Option<String>),
    Break(Option<Spanned<Expr>>),
    Continue,
    For {
        var: Pattern,
        iter: Spanned<Expr>,
        body: Vec<Spanned<Stmt>>,
    },
    While {
        cond: Spanned<Expr>,
        expected_iters: Option<Spanned<Expr>>,
        body: Vec<Spanned<Stmt>>,
    },
    Loop {
        body: Vec<Spanned<Stmt>>,
    },
    If {
        cond: Spanned<Expr>,
        then_branch: Vec<Spanned<Stmt>>,
        else_branch: Option<Vec<Spanned<Stmt>>>,
    },
    Match {
        scrutinee: Spanned<Expr>,
        arms: Vec<(Pattern, Vec<Spanned<Stmt>>)>,
    },
    StepRound {
        round: Spanned<Expr>,
    },
    Time {
        expr: Spanned<Expr>,
        iters: Option<Spanned<Expr>>,
        device: Option<String>,
    },
    BigO {
        target: Spanned<Expr>,
        vary: Vec<(String, Spanned<Expr>)>,
    },
    Plot {
        args: Vec<CallArg>,
    },
    Expr(Spanned<Expr>),
}
