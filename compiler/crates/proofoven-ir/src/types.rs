use proofoven_syntax::{Level, SourceFile, Span};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Effect {
    Pure,
    Prob,
    State,
    Oracle(String),
    Network,
    Abort,
    Trace,
    Io,
    Quantum,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct BigOEstimate {
    pub target: String,
    pub time: String,
    pub rounds: String,
    pub queries: String,
    pub space: String,
    pub declared_cost: Option<String>,
    pub matches_declared: bool,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct BitWordItem {
    pub name: String,
    pub kind: String,
    pub constant_time: bool,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AlgLatQItem {
    pub name: String,
    pub kind: String,
    pub params: Vec<String>,
    pub device_hint: Option<String>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ProtoItem {
    pub name: String,
    pub realizes: Option<String>,
    pub parties: Vec<String>,
    pub rounds_expr: String,
    pub stateful: bool,
    pub requires: Vec<String>,
    pub assuming: Vec<String>,
    pub threat: Option<String>,
    pub has_verify: bool,
    pub has_replay_guard: bool,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ZkTxItem {
    pub name: String,
    pub public_inputs: Vec<String>,
    pub private_witnesses: Vec<String>,
    pub constraint_count: usize,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TheoremItem {
    pub name: String,
    pub claim: Option<String>,
    pub bound: Option<String>,
    pub assuming: Vec<String>,
    pub requires: Vec<String>,
    pub threat: Option<String>,
    pub hop_count: usize,
    pub admit_count: usize,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TypedIr {
    pub blake3_digest: String,
    pub proof_pure_digest: String,
    pub level: Level,
    pub bitword_items: Vec<BitWordItem>,
    pub alglatq_items: Vec<AlgLatQItem>,
    pub proto_items: Vec<ProtoItem>,
    pub zktx_items: Vec<ZkTxItem>,
    pub theorem_items: Vec<TheoremItem>,
    pub effects: Vec<Effect>,
    pub bigo_estimates: Vec<BigOEstimate>,
    pub stripped_non_semantic_count: usize,
    pub ast: SourceFile,
}
