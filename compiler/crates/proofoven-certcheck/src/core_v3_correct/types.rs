//! Core AST, domain, proof, and certificate types (1-to-1 mirror of `CoreV3Correct.lean`).

use num_bigint::BigUint;
use serde::{Deserialize, Serialize};

pub const CORE_V3_CORRECT_SCHEMA_VERSION: u32 = 3;
pub const CORE_V3_CORRECT_KIND: &str = "correctness";
pub const CORRECT_MAX_EXHAUSTIVE: u128 = 100_000;
pub const MAX_CORRECT_EXPR_DEPTH: usize = 512;
pub const MAX_CORRECT_EXPR_NODES: usize = 250_000;
pub const MAX_CORRECT_LIST_LEN: u64 = 10_000;
/// Uniform Lean-safe exhaustive list-length cap matching `CoreV3Correct.lean::MAX_EXHAUSTIVE_LIST_LEN` (`RT3-2-3`).
pub const MAX_EXHAUSTIVE_LIST_LEN: u64 = 64;
pub const MAX_CORRECT_SHIFT_BITS: usize = 4_096;

// ============================================================================
// 1. Core AST (1-to-1 mirror of CoreV3Correct.lean)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CVal {
    Nat(BigUint),
    Bool(bool),
    Pair(Box<CVal>, Box<CVal>),
    List(Vec<CVal>),
    Err,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum CDomain {
    Nat(u64),
    Bool,
    Pair(Box<CDomain>, Box<CDomain>),
    ListOf(Box<CDomain>, Option<u64>),
    AnyNat,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum CExpr {
    Var(String),
    NatLit(u64),
    BoolLit(bool),
    Pair(Box<CExpr>, Box<CExpr>),
    Fst(Box<CExpr>),
    Snd(Box<CExpr>),
    ListNil,
    ListCons(Box<CExpr>, Box<CExpr>),
    MapList { var: String, list: Box<CExpr>, body: Box<CExpr> },
    MapRange { var: String, bound: Box<CExpr>, body: Box<CExpr> },
    ZipMap {
        var_a: String,
        var_b: String,
        list_a: Box<CExpr>,
        list_b: Box<CExpr>,
        body: Box<CExpr>,
    },
    Len(Box<CExpr>),
    Index(Box<CExpr>, Box<CExpr>),
    Add(Box<CExpr>, Box<CExpr>),
    Sub(Box<CExpr>, Box<CExpr>),
    Mul(Box<CExpr>, Box<CExpr>),
    Mod(Box<CExpr>, Box<CExpr>),
    Xor(Box<CExpr>, Box<CExpr>),
    BitAnd(Box<CExpr>, Box<CExpr>),
    BitOr(Box<CExpr>, Box<CExpr>),
    Shl(Box<CExpr>, Box<CExpr>),
    Shr(Box<CExpr>, Box<CExpr>),
    Eq(Box<CExpr>, Box<CExpr>),
    Lt(Box<CExpr>, Box<CExpr>),
    Le(Box<CExpr>, Box<CExpr>),
    BNot(Box<CExpr>),
    BAnd(Box<CExpr>, Box<CExpr>),
    BOr(Box<CExpr>, Box<CExpr>),
    Ite(Box<CExpr>, Box<CExpr>, Box<CExpr>),
    LetIn { name: String, value: Box<CExpr>, body: Box<CExpr> },
    ModAdd(Box<CExpr>, Box<CExpr>, u64),
    ModSub(Box<CExpr>, Box<CExpr>, u64),
    RotList { left: bool, list: Box<CExpr>, amount: Box<CExpr> },
    ReverseList(Box<CExpr>),
    NatList(Vec<u64>),
    Err,
}

/// Per-step Tier C inverse derivation rule (Spec 13 §7.3 → Step 7).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum DerivedRule {
    XorScalar { other: CExpr },
    XorList { other: CExpr },
    AddMod { q: u64, other: CExpr, lhs_data: bool },
    SubMod { q: u64, other: CExpr, lhs_data: bool },
    MapList { inner: Box<DerivedRule> },
    RotList { left: bool, amount: CExpr },
    ReverseList,
    Permute { perm: Vec<u64>, inv: Vec<u64> },
    Sbox { table: Vec<u64>, inv_table: Vec<u64> },
    Feistel { f: CExpr },
    SwapPair,
    Loop { values: Vec<u64>, var: String, body: Vec<DerivedRule> },
    Unsupported,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CCMethod {
    pub params: Vec<String>,
    pub body: CExpr,
    pub precondition: Option<CExpr>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum CCKind {
    SymEnc,
    BlockCipher,
    Pke,
    Kem,
    Codec,
}
impl CCKind {
    pub fn as_lean(self) -> &'static str {
        match self {
            CCKind::SymEnc => ".symEnc",
            CCKind::BlockCipher => ".blockCipher",
            CCKind::Pke => ".pke",
            CCKind::Kem => ".kem",
            CCKind::Codec => ".codec",
        }
    }

    /// Canonical label match for `ProofCertificateV3Correct.scheme_kind` (`W1-P2-05`).
    pub fn matches_label(self, label: &str) -> bool {
        match self {
            CCKind::SymEnc => label == "SymEnc",
            CCKind::BlockCipher => label == "BlockCipher",
            CCKind::Pke => label == "PKE" || label == "Pke",
            CCKind::Kem => label == "KEM" || label == "Kem",
            CCKind::Codec => label == "Codec",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CCScheme {
    pub scheme_name: String,
    pub kind: CCKind,
    pub key_domain: CDomain,
    pub msg_domain: CDomain,
    pub encrypt: CCMethod,
    pub decrypt: CCMethod,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum CorrectProof {
    Exhaustive,
    XorScalar,
    XorListScalarKey,
    XorZipKey,
    AddModScalar(u64),
    AddModListScalarKey(u64),
    AddModZipKey(u64),
    Derived { rules: Vec<DerivedRule> },
}
impl CorrectProof {
    pub fn kind_label(&self) -> &'static str {
        match self {
            CorrectProof::Exhaustive => "exhaustive",
            CorrectProof::XorScalar => "xor_scalar",
            CorrectProof::XorListScalarKey => "xor_list_scalar_key",
            CorrectProof::XorZipKey => "xor_zip_key",
            CorrectProof::AddModScalar(_) => "add_mod_scalar",
            CorrectProof::AddModListScalarKey(_) => "add_mod_list_scalar_key",
            CorrectProof::AddModZipKey(_) => "add_mod_zip_key",
            CorrectProof::Derived { .. } => "derived_steps",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProofCertificateV3Correct {
    pub schema_version: u32,
    pub kind: String,
    pub theorem_name: String,
    pub scheme_name: String,
    pub scheme_kind: String,
    pub core_blake3: String,
    pub core: CCScheme,
    pub proof: CorrectProof,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CertCheckResultV3Correct {
    pub accepted: bool,
    pub core_blake3: String,
    pub theorem_name: String,
    pub proof_kind: String,
    pub error: Option<String>,
}

impl CertCheckResultV3Correct {
    pub(super) fn accept(core_blake3: String, theorem_name: String, proof_kind: &str) -> Self {
        Self {
            accepted: true,
            core_blake3,
            theorem_name,
            proof_kind: proof_kind.to_string(),
            error: None,
        }
    }
    pub(super) fn reject(
        core_blake3: String,
        theorem_name: String,
        proof_kind: &str,
        error: impl Into<String>,
    ) -> Self {
        Self {
            accepted: false,
            core_blake3,
            theorem_name,
            proof_kind: proof_kind.to_string(),
            error: Some(error.into()),
        }
    }
}
