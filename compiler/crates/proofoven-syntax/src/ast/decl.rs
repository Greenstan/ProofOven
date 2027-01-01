use super::expr::{CallArg, Expr};
use super::proof::{GamePatch, ProofItem, StubConstraints, StubIdealModel, TheoremHeaders};
use super::stmt::{AttackBlock, InputBind, ProtoStmt, Stmt};
use super::types::{Level, Param, Span, Spanned, TypeExpr};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct SourceFile {
    pub items: Vec<Spanned<TopDecl>>,
    pub source: String,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Attr {
    pub name: String,
    pub args: Vec<CallArg>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ImportItem {
    pub path: Vec<String>,
    pub group: Vec<String>,
    pub alias: Option<String>,
}

/// A `cohort <Name>(size, threshold: t)` participant cohort declaration
/// (Spec 14 PRO-21). Dedicated AST node instead of an encoded `OnHandler`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CohortDecl {
    pub name: String,
    pub size: Spanned<Expr>,
    pub threshold: Option<Spanned<Expr>>,
}

/// Structured `@ Cost { ... }` annotation on a function (Spec 14 DCL-21).
#[derive(Debug, Clone, PartialEq, Default, Serialize, Deserialize)]
pub struct CostSpec {
    #[serde(default)]
    pub time: Option<Spanned<Expr>>,
    #[serde(default)]
    pub rounds: Option<Spanned<Expr>>,
    #[serde(default)]
    pub queries: Option<Spanned<Expr>>,
    #[serde(default)]
    pub space: Option<Spanned<Expr>>,
    #[serde(default)]
    pub comm_bits: Option<Spanned<Expr>>,
}

impl CostSpec {
    pub fn time_expr(&self) -> Option<&Spanned<Expr>> {
        self.time.as_ref()
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum TopDecl {
    Level(Level),
    Import(Vec<ImportItem>),
    Module {
        attrs: Vec<Attr>,
        name: String,
        params: Vec<Param>,
        body: Vec<Spanned<TopDecl>>,
    },
    SecParam {
        name: String,
        default: Option<Spanned<Expr>>,
    },
    Const {
        name: String,
        ty: Option<TypeExpr>,
        value: Spanned<Expr>,
    },
    TypeAlias {
        name: String,
        params: Vec<Param>,
        target: Option<TypeExpr>,
    },
    Struct {
        attrs: Vec<Attr>,
        name: String,
        fields: Vec<(String, TypeExpr)>,
    },
    Enum {
        attrs: Vec<Attr>,
        name: String,
        variants: Vec<(String, Vec<TypeExpr>)>,
    },
    Algebra {
        attrs: Vec<Attr>,
        name: String,
        params: Vec<Param>,
        bounds: Vec<String>,
        alias: Option<TypeExpr>,
        body: Vec<Spanned<TopDecl>>,
    },
    SBox {
        attrs: Vec<Attr>,
        name: String,
        param: Param,
        ret: Option<TypeExpr>,
        /// Optional `where` binding list (DCL-14): local bindings evaluated before
        /// the sbox table/body.
        #[serde(default)]
        where_binds: Vec<(String, Spanned<Expr>)>,
        table: Option<Vec<Spanned<Expr>>>,
        body: Vec<Spanned<Stmt>>,
    },
    Scheme {
        attrs: Vec<Attr>,
        name: String,
        params: Vec<Param>,
        #[serde(default)]
        kinds: Vec<String>,
        bounds: Vec<String>,
        body: Vec<Spanned<TopDecl>>,
    },
    SchemeAlias {
        attrs: Vec<Attr>,
        name: String,
        value: Spanned<Expr>,
    },
    Impl {
        attrs: Vec<Attr>,
        path: Vec<String>,
        for_ty: Option<TypeExpr>,
        #[serde(default)]
        where_clause: Option<Spanned<Expr>>,
        body: Vec<Spanned<TopDecl>>,
    },
    Stub {
        attrs: Vec<Attr>,
        name: String,
        params: Vec<Param>,
        ty: Option<TypeExpr>,
        #[serde(default)]
        as_ideal: Option<Spanned<StubIdealModel>>,
        #[serde(default)]
        constraints: StubConstraints,
        body: Vec<Spanned<Stmt>>,
    },
    Oracle {
        attrs: Vec<Attr>,
        name: String,
        params: Vec<Param>,
        ty: Option<TypeExpr>,
        body: Vec<Spanned<Stmt>>,
    },
    Assumption {
        attrs: Vec<Attr>,
        name: String,
        params: Vec<Param>,
        body: Vec<Spanned<Stmt>>,
        #[serde(default)]
        games: Vec<Spanned<TopDecl>>,
    },
    Reduction {
        attrs: Vec<Attr>,
        name: String,
        params: Vec<Param>,
        assumption: Option<Spanned<Expr>>,
        body: Vec<Spanned<Stmt>>,
        #[serde(default)]
        methods: Vec<Spanned<TopDecl>>,
    },
    Functionality {
        attrs: Vec<Attr>,
        name: String,
        params: Vec<Param>,
        parties: Vec<String>,
        state: Vec<(String, Spanned<Expr>)>,
        leakage: Vec<(String, Option<TypeExpr>)>,
        body: Vec<Spanned<ProtoStmt>>,
        #[serde(default)]
        cohorts: Vec<Spanned<CohortDecl>>,
    },
    Protocol {
        attrs: Vec<Attr>,
        name: String,
        params: Vec<Param>,
        #[serde(default)]
        parties: Vec<String>,
        realizes: Option<Spanned<Expr>>,
        requires: Vec<Spanned<Expr>>,
        assuming: Vec<Spanned<Expr>>,
        threat: Option<String>,
        oracles: Vec<(String, Spanned<Expr>)>,
        #[serde(default)]
        channels: Vec<Spanned<String>>,
        body: Vec<Spanned<ProtoStmt>>,
        #[serde(default)]
        cohorts: Vec<Spanned<CohortDecl>>,
    },
    ZkTx {
        attrs: Vec<Attr>,
        name: String,
        public_params: Vec<Param>,
        private_params: Vec<Param>,
        state: Vec<(String, Spanned<Expr>)>,
        requires: Vec<Spanned<Stmt>>,
    },
    Game {
        attrs: Vec<Attr>,
        name: String,
        params: Vec<Param>,
        base: Option<Spanned<Expr>>,
        patches: Vec<Spanned<GamePatch>>,
        body: Vec<Spanned<Stmt>>,
    },
    Simulator {
        attrs: Vec<Attr>,
        name: String,
        for_proto: Spanned<Expr>,
        realizing: Spanned<Expr>,
        synthesize: bool,
        body: Vec<Spanned<Stmt>>,
    },
    Scenario {
        attrs: Vec<Attr>,
        name: String,
        target: Spanned<Expr>,
        seed: Option<u64>,
        inputs: Vec<Spanned<InputBind>>,
        parties: Vec<String>,
        attacks: Vec<Spanned<AttackBlock>>,
        steps: Vec<Spanned<Stmt>>,
        expects: Vec<Spanned<Expr>>,
    },
    Detector {
        attrs: Vec<Attr>,
        name: String,
        ir_layer: String,
        body: Vec<Spanned<Stmt>>,
    },
    AttackModel {
        attrs: Vec<Attr>,
        name: String,
        ir_layer: String,
        body: Vec<Spanned<Stmt>>,
    },
    Test {
        attrs: Vec<Attr>,
        name: String,
        body: Vec<Spanned<Stmt>>,
    },
    Property {
        attrs: Vec<Attr>,
        name: String,
        trials: usize,
        body: Vec<Spanned<Stmt>>,
    },
    Bench {
        attrs: Vec<Attr>,
        name: Option<String>,
        body: Vec<Spanned<Stmt>>,
    },
    Fn {
        attrs: Vec<Attr>,
        name: String,
        params: Vec<Param>,
        ret: Option<TypeExpr>,
        #[serde(default)]
        cost: Option<CostSpec>,
        #[serde(default)]
        decreases: Option<Spanned<Expr>>,
        body: Vec<Spanned<Stmt>>,
    },
    Sketch {
        attrs: Vec<Attr>,
        name: String,
        params: Vec<Param>,
        ret: Option<TypeExpr>,
    },
    Lemma {
        attrs: Vec<Attr>,
        name: String,
        params: Vec<Param>,
        headers: TheoremHeaders,
        proof: Vec<Spanned<ProofItem>>,
    },
    Theorem {
        attrs: Vec<Attr>,
        name: String,
        params: Vec<Param>,
        headers: TheoremHeaders,
        proof: Vec<Spanned<ProofItem>>,
        refine: Vec<Spanned<Stmt>>,
    },
    Refine {
        target: String,
        body: Vec<Spanned<Stmt>>,
    },
    Stmt(Stmt),
}
