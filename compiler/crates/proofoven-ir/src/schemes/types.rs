use proofoven_syntax::{Span, TypeExpr};
use serde::{Deserialize, Serialize};

use crate::type_canon::CanonType;

use super::kinds::SchemeKind;
use super::rational::parse_decimal_ratio_f64;

// ===========================================================================
// 2. Public Analysis Records (Cached on `TypedIr.schemes`)
// ===========================================================================

/// Analyzed parameter metadata for a scheme method.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct MethodParamInfo {
    pub name: String,
    pub ty: Option<TypeExpr>,
    pub canon_ty: CanonType,
    pub has_default: bool,
}

/// Analyzed method metadata inside a `scheme` declaration.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct SchemeMethodInfo {
    pub name: String,
    pub role_key: Option<String>,
    pub params: Vec<MethodParamInfo>,
    pub ret: Option<TypeExpr>,
    pub canon_ret: CanonType,
    pub probabilistic: bool,
    pub is_alias: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub alias_target: Option<String>,
    pub span: Span,
}

/// Parameter role mapping inferred by partner alignment or explicit `@roles(...)`.
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct InferredRoles {
    pub msg: Option<String>,
    pub key: Option<String>,
    pub pk: Option<String>,
    pub sk: Option<String>,
    pub ct: Vec<String>,
    pub shared: Vec<String>,
    pub sig: Option<String>,
    pub tag: Option<String>,
    pub ss: Option<String>,
    pub nonce: Option<String>,
    pub iv: Option<String>,
    pub aad: Option<String>,
}

/// Diagnostic finding emitted by scheme contract or body analysis.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SchemeDiag {
    pub code: String,
    pub is_error: bool,
    pub message: String,
    pub repair: String,
    pub span: Span,
}

/// Complete static analysis summary for a `scheme` declaration.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct SchemeInfo {
    pub name: String,
    pub qualified_name: String,
    pub span: Span,
    pub inferred_kind: Option<SchemeKind>,
    pub declared_kinds: Vec<SchemeKind>,
    pub legacy_bounds: Vec<SchemeKind>,
    pub is_aead: bool,
    pub strict_contract: bool,
    pub effective_kind: Option<SchemeKind>,
    pub applicable_notions: Vec<String>,
    pub methods: Vec<SchemeMethodInfo>,
    pub roles: Option<InferredRoles>,
    pub probabilistic_encrypt: bool,
    pub one_way: bool,
    pub allow_missing_inverse: bool,
    pub no_auto_test: bool,
    pub auto_test_trials: Option<usize>,
    pub correctness_delta: Option<(String, String)>,
    pub contract_diags: Vec<SchemeDiag>,
    pub body_warnings: Vec<SchemeDiag>,
}

impl SchemeInfo {
    /// Approximate `@correctness(delta = num / den)` as `f64`, when present.
    pub fn correctness_delta_f64(&self) -> Option<f64> {
        let (num_str, den_str) = self.correctness_delta.as_ref()?;
        parse_decimal_ratio_f64(num_str, den_str)
    }
}
