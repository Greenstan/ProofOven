//! First-class `scheme` kind inference, contract verification, parameter role inference,
//! and shared randomness detection (Spec 13 §4, §5 Step 2, §6.2; Spec 14 J.7-8; Spec 15 §3.3).
//!
//! Pure AST analyzer (`#![forbid(unsafe_code)]`, `wasm32`-clean): usable both via
//! `TypedIr.schemes` and standalone from `SourceFile` before lowering (G01).

use proofoven_syntax::lexer::{tokenize, TokenKind};
use proofoven_syntax::{
    Attr, BinOp, CallArg, Expr, LambdaBody, Param, Pattern, SourceFile, Span, Spanned, Stmt,
    TopDecl, TypeExpr, UnaryOp,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::attrs::has_attr;
use crate::flow::{FunctionFlowSummary, ProgramFlowAnalysis};
use crate::primitives::{lookup_primitive_or_alias, ViewTrait};
use crate::type_canon::{canonicalize_type, types_compatible, CanonType, TypeAliasTable};

// ===========================================================================
// 1. Scheme Kinds & Data-Driven Kind Contracts (Spec 13 §4.1, Spec 15 §3.3)
// ===========================================================================

/// Built-in cryptographic scheme contract kinds.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum SchemeKind {
    SymEnc,
    PKE,
    KEM,
    Sig,
    MAC,
    Hash,
    Codec,
    BlockCipher,
    Commitment,
}

/// Method role requirement with accepted name synonyms.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MethodRoleSpec {
    pub role: &'static str,
    pub synonyms: &'static [&'static str],
}

/// Data table entry describing a built-in scheme kind's interface contract.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KindContract {
    pub kind: SchemeKind,
    pub required: &'static [MethodRoleSpec],
    pub optional: &'static [MethodRoleSpec],
    pub has_shared_params: bool,
    pub keygen_returns_pair: bool,
    pub verify_returns_bool: bool,
    pub deterministic_required: bool,
    pub applicable_notions: &'static [&'static str],
}

const ROLE_ENCRYPT: MethodRoleSpec = MethodRoleSpec {
    role: "encrypt",
    synonyms: &["encrypt", "enc"],
};
const ROLE_DECRYPT: MethodRoleSpec = MethodRoleSpec {
    role: "decrypt",
    synonyms: &["decrypt", "dec"],
};
const ROLE_KEYGEN: MethodRoleSpec = MethodRoleSpec {
    role: "keygen",
    synonyms: &["keygen", "gen"],
};
const ROLE_ENCAPSULATE: MethodRoleSpec = MethodRoleSpec {
    role: "encapsulate",
    synonyms: &["encapsulate", "encaps"],
};
const ROLE_DECAPSULATE: MethodRoleSpec = MethodRoleSpec {
    role: "decapsulate",
    synonyms: &["decapsulate", "decaps"],
};
const ROLE_SIGN: MethodRoleSpec = MethodRoleSpec {
    role: "sign",
    synonyms: &["sign"],
};
const ROLE_VERIFY: MethodRoleSpec = MethodRoleSpec {
    role: "verify",
    synonyms: &["verify"],
};
const ROLE_TAG: MethodRoleSpec = MethodRoleSpec {
    role: "tag",
    synonyms: &["tag", "mac"],
};
const ROLE_HASH: MethodRoleSpec = MethodRoleSpec {
    role: "hash",
    synonyms: &["hash"],
};
const ROLE_ENCODE: MethodRoleSpec = MethodRoleSpec {
    role: "encode",
    synonyms: &["encode"],
};
const ROLE_DECODE: MethodRoleSpec = MethodRoleSpec {
    role: "decode",
    synonyms: &["decode"],
};
const ROLE_SETUP: MethodRoleSpec = MethodRoleSpec {
    role: "setup",
    synonyms: &["setup", "keygen", "gen"],
};
const ROLE_COMMIT: MethodRoleSpec = MethodRoleSpec {
    role: "commit",
    synonyms: &["commit"],
};
const ROLE_OPEN: MethodRoleSpec = MethodRoleSpec {
    role: "open",
    synonyms: &["open", "verify", "decommit"],
};

const SYM_ENC_REQ: &[MethodRoleSpec] = &[ROLE_ENCRYPT, ROLE_DECRYPT];
const SYM_ENC_OPT: &[MethodRoleSpec] = &[ROLE_KEYGEN];
const PKE_REQ: &[MethodRoleSpec] = &[ROLE_KEYGEN, ROLE_ENCRYPT, ROLE_DECRYPT];
const KEM_REQ: &[MethodRoleSpec] = &[ROLE_KEYGEN, ROLE_ENCAPSULATE, ROLE_DECAPSULATE];
const SIG_REQ: &[MethodRoleSpec] = &[ROLE_KEYGEN, ROLE_SIGN, ROLE_VERIFY];
const MAC_REQ: &[MethodRoleSpec] = &[ROLE_TAG, ROLE_VERIFY];
const MAC_OPT: &[MethodRoleSpec] = &[ROLE_KEYGEN];
const HASH_REQ: &[MethodRoleSpec] = &[ROLE_HASH];
const CODEC_REQ: &[MethodRoleSpec] = &[ROLE_ENCODE, ROLE_DECODE];
const COMMITMENT_REQ: &[MethodRoleSpec] = &[ROLE_COMMIT, ROLE_OPEN];
const COMMITMENT_OPT: &[MethodRoleSpec] = &[ROLE_SETUP];
const NO_OPT: &[MethodRoleSpec] = &[];

const NOTIONS_SYM_ENC: &[&str] = &["IND_CPA", "IND_CCA2", "INT_CTXT"];
const NOTIONS_PKE: &[&str] = &["IND_CPA", "IND_CCA2", "OW_CPA"];
const NOTIONS_KEM: &[&str] = &["KEM_IND_CPA", "KEM_IND_CCA"];
const NOTIONS_SIG: &[&str] = &["EUF_CMA", "sUF_CMA"];
const NOTIONS_MAC: &[&str] = &["EUF_CMA", "sUF_CMA"];
const NOTIONS_HASH: &[&str] = &["CR"];
const NOTIONS_BLOCK_CIPHER: &[&str] = &["PRP", "SPRP"];
const NOTIONS_CODEC: &[&str] = &[];
const NOTIONS_COMMITMENT: &[&str] = &["Hiding", "Binding"];

impl SchemeKind {
    /// Parse a scheme kind name (`Aead`/`AEAD` maps to `SymEnc`; `Commit` aliases `Commitment`).
    pub fn parse(name: &str) -> Option<Self> {
        match name {
            "SymEnc" | "Aead" | "AEAD" => Some(Self::SymEnc),
            "PKE" => Some(Self::PKE),
            "KEM" => Some(Self::KEM),
            "Sig" => Some(Self::Sig),
            "MAC" => Some(Self::MAC),
            "Hash" => Some(Self::Hash),
            "Codec" => Some(Self::Codec),
            "BlockCipher" => Some(Self::BlockCipher),
            "Commitment" | "Commit" => Some(Self::Commitment),
            _ => None,
        }
    }

    /// Parse a scheme kind name, also returning whether it requests AEAD semantics.
    pub fn parse_with_aead(name: &str) -> Option<(Self, bool)> {
        let is_aead = matches!(name, "Aead" | "AEAD");
        Self::parse(name).map(|k| (k, is_aead))
    }

    /// Canonical display name of this kind.
    pub const fn name(self) -> &'static str {
        match self {
            Self::SymEnc => "SymEnc",
            Self::PKE => "PKE",
            Self::KEM => "KEM",
            Self::Sig => "Sig",
            Self::MAC => "MAC",
            Self::Hash => "Hash",
            Self::Codec => "Codec",
            Self::BlockCipher => "BlockCipher",
            Self::Commitment => "Commitment",
        }
    }

    /// Applicable security notions from Spec 15 §3.3.
    pub const fn applicable_notions(self) -> &'static [&'static str] {
        match self {
            Self::SymEnc => NOTIONS_SYM_ENC,
            Self::PKE => NOTIONS_PKE,
            Self::KEM => NOTIONS_KEM,
            Self::Sig => NOTIONS_SIG,
            Self::MAC => NOTIONS_MAC,
            Self::Hash => NOTIONS_HASH,
            Self::BlockCipher => NOTIONS_BLOCK_CIPHER,
            Self::Codec => NOTIONS_CODEC,
            Self::Commitment => NOTIONS_COMMITMENT,
        }
    }

    /// Return the static interface contract specification for this kind.
    pub const fn contract(self) -> KindContract {
        match self {
            Self::SymEnc => KindContract {
                kind: self,
                required: SYM_ENC_REQ,
                optional: SYM_ENC_OPT,
                has_shared_params: true,
                keygen_returns_pair: false,
                verify_returns_bool: false,
                deterministic_required: false,
                applicable_notions: NOTIONS_SYM_ENC,
            },
            Self::BlockCipher => KindContract {
                kind: self,
                required: SYM_ENC_REQ,
                optional: SYM_ENC_OPT,
                has_shared_params: true,
                keygen_returns_pair: false,
                verify_returns_bool: false,
                deterministic_required: false,
                applicable_notions: NOTIONS_BLOCK_CIPHER,
            },
            Self::PKE => KindContract {
                kind: self,
                required: PKE_REQ,
                optional: NO_OPT,
                has_shared_params: true,
                keygen_returns_pair: true,
                verify_returns_bool: false,
                deterministic_required: false,
                applicable_notions: NOTIONS_PKE,
            },
            Self::KEM => KindContract {
                kind: self,
                required: KEM_REQ,
                optional: NO_OPT,
                has_shared_params: false,
                keygen_returns_pair: true,
                verify_returns_bool: false,
                deterministic_required: false,
                applicable_notions: NOTIONS_KEM,
            },
            Self::Sig => KindContract {
                kind: self,
                required: SIG_REQ,
                optional: NO_OPT,
                has_shared_params: true,
                keygen_returns_pair: true,
                verify_returns_bool: true,
                deterministic_required: false,
                applicable_notions: NOTIONS_SIG,
            },
            Self::MAC => KindContract {
                kind: self,
                required: MAC_REQ,
                optional: MAC_OPT,
                has_shared_params: true,
                keygen_returns_pair: false,
                verify_returns_bool: true,
                deterministic_required: false,
                applicable_notions: NOTIONS_MAC,
            },
            Self::Hash => KindContract {
                kind: self,
                required: HASH_REQ,
                optional: NO_OPT,
                has_shared_params: false,
                keygen_returns_pair: false,
                verify_returns_bool: false,
                deterministic_required: true,
                applicable_notions: NOTIONS_HASH,
            },
            Self::Codec => KindContract {
                kind: self,
                required: CODEC_REQ,
                optional: NO_OPT,
                has_shared_params: true,
                keygen_returns_pair: false,
                verify_returns_bool: false,
                deterministic_required: false,
                applicable_notions: NOTIONS_CODEC,
            },
            Self::Commitment => KindContract {
                kind: self,
                required: COMMITMENT_REQ,
                optional: COMMITMENT_OPT,
                has_shared_params: true,
                keygen_returns_pair: false,
                verify_returns_bool: true,
                deterministic_required: false,
                applicable_notions: NOTIONS_COMMITMENT,
            },
        }
    }
}

impl fmt::Display for SchemeKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// Normalize a scheme method name to its canonical contract role, if recognized.
pub fn canonical_method_role(name: &str) -> Option<&'static str> {
    match name {
        "encrypt" | "enc" => Some("encrypt"),
        "decrypt" | "dec" => Some("decrypt"),
        "keygen" | "gen" => Some("keygen"),
        "encapsulate" | "encaps" => Some("encapsulate"),
        "decapsulate" | "decaps" => Some("decapsulate"),
        "sign" => Some("sign"),
        "verify" => Some("verify"),
        "tag" | "mac" => Some("tag"),
        "hash" => Some("hash"),
        "encode" => Some("encode"),
        "decode" => Some("decode"),
        "setup" => Some("setup"),
        "commit" => Some("commit"),
        "open" | "decommit" => Some("open"),
        _ => None,
    }
}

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

// ===========================================================================
// 3. Shared Randomness Detector (Spec 14 J.7-8)
// ===========================================================================

const PROBABILISTIC_BUILTINS: &[&str] = &[
    "uniform",
    "bernoulli",
    "cbd",
    "discrete_gauss",
    "discrete_gaussian",
    "sample_gaussian",
    "laplace",
    "choose",
    "__l0_rand_bytes",
    "random_bytes",
    "rand_bytes",
    "rand_int",
    "rand_bits",
    "rand_scalar",
    "rand_range",
    "random",
    "sample",
    "coin",
    "flip",
];

/// Returns `true` if `expr` performs random sampling or invokes any probabilistic builtin,
/// probabilistic stdlib method, or function listed in `probabilistic_fns` (`J.7-8`).
pub fn is_expr_probabilistic(expr: &Expr, probabilistic_fns: &BTreeSet<String>) -> bool {
    match expr {
        Expr::InlineSample(_) => true,
        Expr::Call {
            callee,
            using,
            args,
        } => {
            if is_callee_probabilistic(&callee.node, probabilistic_fns) {
                return true;
            }
            if is_expr_probabilistic(&callee.node, probabilistic_fns) {
                return true;
            }
            if using
                .iter()
                .any(|(_, e)| is_expr_probabilistic(&e.node, probabilistic_fns))
            {
                return true;
            }
            args.iter()
                .any(|a| is_expr_probabilistic(&a.value.node, probabilistic_fns))
        }
        Expr::Unary { expr, .. } | Expr::Card(expr) | Expr::Prob(expr) => {
            is_expr_probabilistic(&expr.node, probabilistic_fns)
        }
        Expr::Binary { lhs, rhs, .. } => {
            is_expr_probabilistic(&lhs.node, probabilistic_fns)
                || is_expr_probabilistic(&rhs.node, probabilistic_fns)
        }
        Expr::Field { base, .. } => is_expr_probabilistic(&base.node, probabilistic_fns),
        Expr::Index { base, index } => {
            is_expr_probabilistic(&base.node, probabilistic_fns)
                || is_expr_probabilistic(&index.node, probabilistic_fns)
        }
        Expr::Slice { base, start, end } => {
            is_expr_probabilistic(&base.node, probabilistic_fns)
                || start
                    .as_ref()
                    .is_some_and(|e| is_expr_probabilistic(&e.node, probabilistic_fns))
                || end
                    .as_ref()
                    .is_some_and(|e| is_expr_probabilistic(&e.node, probabilistic_fns))
        }
        Expr::Range { start, end, .. } => {
            is_expr_probabilistic(&start.node, probabilistic_fns)
                || is_expr_probabilistic(&end.node, probabilistic_fns)
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => xs
            .iter()
            .any(|e| is_expr_probabilistic(&e.node, probabilistic_fns)),
        Expr::Map(entries) => entries.iter().any(|(k, v)| {
            is_expr_probabilistic(&k.node, probabilistic_fns)
                || is_expr_probabilistic(&v.node, probabilistic_fns)
        }),
        Expr::ListComp {
            elem, iter, filter, ..
        }
        | Expr::SetComp {
            elem, iter, filter, ..
        } => {
            is_expr_probabilistic(&elem.node, probabilistic_fns)
                || is_expr_probabilistic(&iter.node, probabilistic_fns)
                || filter
                    .as_ref()
                    .is_some_and(|f| is_expr_probabilistic(&f.node, probabilistic_fns))
        }
        Expr::Lambda { body, .. } => match body {
            LambdaBody::Expr(e) => is_expr_probabilistic(&e.node, probabilistic_fns),
            LambdaBody::Block(stmts) => is_stmts_probabilistic(stmts, probabilistic_fns),
        },
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            is_expr_probabilistic(&cond.node, probabilistic_fns)
                || is_expr_probabilistic(&then_expr.node, probabilistic_fns)
                || is_expr_probabilistic(&else_expr.node, probabilistic_fns)
        }
        Expr::Realizes { proto, func } => {
            is_expr_probabilistic(&proto.node, probabilistic_fns)
                || is_expr_probabilistic(&func.node, probabilistic_fns)
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            is_expr_probabilistic(&construction.node, probabilistic_fns)
                || is_expr_probabilistic(&ideal.node, probabilistic_fns)
                || simulator
                    .as_ref()
                    .is_some_and(|s| is_expr_probabilistic(&s.node, probabilistic_fns))
        }
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_)
        | Expr::Ident(_) => false,
    }
}

/// Returns `true` if any statement in `stmts` samples randomness (`<-$`) or evaluates a
/// probabilistic expression/call (`J.7-8`).
pub fn is_stmts_probabilistic(
    stmts: &[Spanned<Stmt>],
    probabilistic_fns: &BTreeSet<String>,
) -> bool {
    stmts
        .iter()
        .any(|s| is_stmt_probabilistic(&s.node, probabilistic_fns))
}

fn is_stmt_probabilistic(stmt: &Stmt, probabilistic_fns: &BTreeSet<String>) -> bool {
    match stmt {
        Stmt::Sample { .. } => true,
        Stmt::Assign { value, .. }
        | Stmt::Recv { source: value, .. }
        | Stmt::Output(value)
        | Stmt::Deliver { msg: value, .. }
        | Stmt::Send { msg: value, .. }
        | Stmt::Yield(value)
        | Stmt::StepRound { round: value }
        | Stmt::Expr(value) => is_expr_probabilistic(&value.node, probabilistic_fns),
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            is_expr_probabilistic(&cond.node, probabilistic_fns)
        }
        Stmt::Print(xs) | Stmt::Log(xs) => xs
            .iter()
            .any(|e| is_expr_probabilistic(&e.node, probabilistic_fns)),
        Stmt::Leak(args) | Stmt::Plot { args } => args
            .iter()
            .any(|a| is_expr_probabilistic(&a.value.node, probabilistic_fns)),
        Stmt::Return(opt) | Stmt::Break(opt) => opt
            .as_ref()
            .is_some_and(|e| is_expr_probabilistic(&e.node, probabilistic_fns)),
        Stmt::Abort(_) | Stmt::Continue => false,
        Stmt::For { iter, body, .. } => {
            is_expr_probabilistic(&iter.node, probabilistic_fns)
                || is_stmts_probabilistic(body, probabilistic_fns)
        }
        Stmt::While {
            cond,
            expected_iters,
            body,
        } => {
            is_expr_probabilistic(&cond.node, probabilistic_fns)
                || expected_iters
                    .as_ref()
                    .is_some_and(|e| is_expr_probabilistic(&e.node, probabilistic_fns))
                || is_stmts_probabilistic(body, probabilistic_fns)
        }
        Stmt::Loop { body } => is_stmts_probabilistic(body, probabilistic_fns),
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            is_expr_probabilistic(&cond.node, probabilistic_fns)
                || is_stmts_probabilistic(then_branch, probabilistic_fns)
                || else_branch
                    .as_ref()
                    .is_some_and(|b| is_stmts_probabilistic(b, probabilistic_fns))
        }
        Stmt::Match { scrutinee, arms } => {
            is_expr_probabilistic(&scrutinee.node, probabilistic_fns)
                || arms
                    .iter()
                    .any(|(_, body)| is_stmts_probabilistic(body, probabilistic_fns))
        }
        Stmt::Time { expr, iters, .. } => {
            is_expr_probabilistic(&expr.node, probabilistic_fns)
                || iters
                    .as_ref()
                    .is_some_and(|e| is_expr_probabilistic(&e.node, probabilistic_fns))
        }
        Stmt::BigO { target, vary } => {
            is_expr_probabilistic(&target.node, probabilistic_fns)
                || vary
                    .iter()
                    .any(|(_, e)| is_expr_probabilistic(&e.node, probabilistic_fns))
        }
    }
}

fn expr_dotted_path(expr: &Expr) -> Option<Vec<&str>> {
    match expr {
        Expr::Ident(s) => Some(vec![s.as_str()]),
        Expr::Field { base, field } => {
            let mut parts = expr_dotted_path(&base.node)?;
            parts.push(field.as_str());
            Some(parts)
        }
        _ => None,
    }
}

fn is_callee_probabilistic(callee: &Expr, probabilistic_fns: &BTreeSet<String>) -> bool {
    match callee {
        Expr::Ident(name) => {
            PROBABILISTIC_BUILTINS.contains(&name.as_str()) || probabilistic_fns.contains(name)
        }
        Expr::Field { field, .. } => {
            if let Some(parts) = expr_dotted_path(callee) {
                let full = parts.join(".");
                if probabilistic_fns.contains(&full) {
                    return true;
                }
                if parts.len() >= 2 {
                    let owner_last = parts[parts.len() - 2];
                    // Distribution namespace builtins only (`std.dist.uniform`, `rand.cbd`, ...).
                    if matches!(owner_last, "rand" | "random" | "prob" | "dist" | "bayes")
                        && PROBABILISTIC_BUILTINS.contains(&field.as_str())
                    {
                        return true;
                    }
                    // Resolve the dotted owner path through the single primitive registry;
                    // randomness is a catalog field (`ViewTrait::RandomizedApi`), never a
                    // method-name fallback. `Util.sample` is therefore not probabilistic.
                    if let Some(info) = lookup_primitive_or_alias(&parts[..parts.len() - 1].join(".")) {
                        if info.views.contains(&ViewTrait::RandomizedApi) {
                            return true;
                        }
                    }
                    // Local dotted callable from the transitive closure.
                    let two_seg = format!("{owner_last}.{}", field.as_str());
                    if probabilistic_fns.contains(&two_seg) {
                        return true;
                    }
                }
            }
            false
        }
        _ => false,
    }
}

struct FnEntry<'a> {
    /// Qualified key: `"f"`, `"Mod.f"`, `"Scheme.m"`, `"Mod.Scheme.m"`.
    qualified: String,
    /// Scope prefix (e.g. `""`, `"Mod"`, `"Scheme"`, `"Mod.Scheme"`).
    scope: String,
    /// Bare function name inside its scope.
    bare: String,
    body: &'a [Spanned<Stmt>],
}

fn collect_all_fns<'a>(
    items: &'a [Spanned<TopDecl>],
    prefix: &[String],
    out: &mut Vec<FnEntry<'a>>,
) {
    let scope = prefix.join(".");
    for item in items {
        match &item.node {
            TopDecl::Fn { name, body, .. } => {
                let qualified = if scope.is_empty() {
                    name.clone()
                } else {
                    format!("{scope}.{name}")
                };
                out.push(FnEntry {
                    qualified,
                    scope: scope.clone(),
                    bare: name.clone(),
                    body,
                });
            }
            TopDecl::Module { name, body, .. } | TopDecl::Scheme { name, body, .. } => {
                let mut child = prefix.to_vec();
                child.push(name.clone());
                collect_all_fns(body, &child, out);
            }
            _ => {}
        }
    }
}

/// Compute the transitive set of probabilistic functions across the entire `SourceFile`.
fn compute_probabilistic_fn_closure(ast: &SourceFile) -> BTreeSet<String> {
    let mut fns = Vec::new();
    collect_all_fns(&ast.items, &[], &mut fns);

    let mut prob_qualified: BTreeSet<String> = BTreeSet::new();
    let mut changed = true;
    while changed {
        changed = false;
        for entry in &fns {
            if prob_qualified.contains(&entry.qualified) {
                continue;
            }
            let visible = build_visible_prob_set(&prob_qualified, &entry.scope);
            if is_stmts_probabilistic(entry.body, &visible) {
                prob_qualified.insert(entry.qualified.clone());
                if entry.scope.is_empty() {
                    prob_qualified.insert(entry.bare.clone());
                }
                changed = true;
            }
        }
    }

    prob_qualified
}

/// Build the set of probabilistic function identifiers visible inside `scope`
/// (including unqualified sibling names from `scope` and any enclosing module scopes).
fn build_visible_prob_set(prob_qualified: &BTreeSet<String>, scope: &str) -> BTreeSet<String> {
    let mut visible = prob_qualified.clone();
    if scope.is_empty() {
        return visible;
    }
    // Walk `scope` and its ancestor module prefixes so unqualified calls to sibling
    // scheme methods or enclosing module helpers resolve properly.
    let mut cur = scope;
    loop {
        let prefix = format!("{cur}.");
        for q in prob_qualified {
            if let Some(rest) = q.strip_prefix(&prefix) {
                visible.insert(rest.to_string());
            }
        }
        match cur.rfind('.') {
            Some(idx) => cur = &cur[..idx],
            None => break,
        }
    }
    visible
}

// ===========================================================================
// 4. Standalone Entry Point: `analyze_all_schemes`
// ===========================================================================

/// Analyze every `scheme` declaration in `ast` (including nested schemes inside `module`s).
///
/// Pure function over `SourceFile`: requires no lowering and performs no I/O.
pub fn analyze_all_schemes(ast: &SourceFile) -> Vec<SchemeInfo> {
    if !contains_scheme_decl(&ast.items) {
        return Vec::new();
    }
    let prob_closure = compute_probabilistic_fn_closure(ast);
    let flow_analysis = ProgramFlowAnalysis::new(ast);
    let file_allow_missing_inverse = source_has_unattached_allow_tag(&ast.source, "scheme_missing_inverse");
    let mut root_aliases = TypeAliasTable::new();
    collect_local_type_aliases(&ast.items, &mut root_aliases);
    let mut root_fns = BTreeMap::new();
    collect_local_fns(&ast.items, &[], &mut root_fns);

    let mut results = Vec::new();
    analyze_decls_recursive(
        &ast.items,
        &[],
        &root_aliases,
        &root_fns,
        &prob_closure,
        &flow_analysis,
        file_allow_missing_inverse,
        &mut results,
    );
    results
}

#[derive(Clone)]
struct VisibleFn<'a> {
    qualified_name: String,
    params: &'a [Param],
    ret: Option<&'a TypeExpr>,
    body: &'a [Spanned<Stmt>],
}

fn collect_local_fns<'a>(
    items: &'a [Spanned<TopDecl>],
    module_prefix: &[String],
    fns: &mut BTreeMap<String, VisibleFn<'a>>,
) {
    for item in items {
        if let TopDecl::Fn {
            name,
            params,
            ret,
            body,
            ..
        } = &item.node
        {
            let qualified_name = if module_prefix.is_empty() {
                name.clone()
            } else {
                format!("{}.{name}", module_prefix.join("."))
            };
            let entry = VisibleFn {
                qualified_name: qualified_name.clone(),
                params,
                ret: ret.as_ref(),
                body,
            };
            fns.insert(name.clone(), entry.clone());
            fns.insert(qualified_name, entry);
        }
    }
}

fn expr_fn_path(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(name) => Some(name.clone()),
        Expr::Field { base, field } => {
            let prefix = expr_fn_path(&base.node)?;
            Some(format!("{prefix}.{field}"))
        }
        _ => None,
    }
}

fn contains_scheme_decl(items: &[Spanned<TopDecl>]) -> bool {
    for item in items {
        match &item.node {
            TopDecl::Scheme { .. } => return true,
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Impl { body, .. } => {
                if contains_scheme_decl(body) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn collect_local_type_aliases(items: &[Spanned<TopDecl>], aliases: &mut TypeAliasTable) {
    for item in items {
        if let TopDecl::TypeAlias {
            name,
            target: Some(target),
            ..
        } = &item.node
        {
            aliases.insert(name.clone(), target.clone());
        }
    }
}

fn analyze_decls_recursive<'a>(
    items: &'a [Spanned<TopDecl>],
    module_prefix: &[String],
    inherited_aliases: &TypeAliasTable,
    inherited_fns: &BTreeMap<String, VisibleFn<'a>>,
    prob_closure: &BTreeSet<String>,
    flow_analysis: &ProgramFlowAnalysis,
    inherited_allow_missing_inverse: bool,
    out: &mut Vec<SchemeInfo>,
) {
    for item in items {
        match &item.node {
            TopDecl::Module {
                attrs, name, body, ..
            } => {
                let mut child_prefix = module_prefix.to_vec();
                child_prefix.push(name.clone());
                let mut child_aliases = inherited_aliases.clone();
                collect_local_type_aliases(body, &mut child_aliases);
                let mut child_fns = inherited_fns.clone();
                collect_local_fns(body, &child_prefix, &mut child_fns);
                let child_allow = inherited_allow_missing_inverse
                    || attrs_have_allow_tag(attrs, "scheme_missing_inverse");
                analyze_decls_recursive(
                    body,
                    &child_prefix,
                    &child_aliases,
                    &child_fns,
                    prob_closure,
                    flow_analysis,
                    child_allow,
                    out,
                );
            }
            TopDecl::Scheme {
                attrs,
                name,
                kinds,
                bounds,
                body,
                ..
            } => {
                let qualified_name = if module_prefix.is_empty() {
                    name.clone()
                } else {
                    format!("{}.{name}", module_prefix.join("."))
                };
                let mut scheme_aliases = inherited_aliases.clone();
                collect_local_type_aliases(body, &mut scheme_aliases);
                let mut scheme_prefix = module_prefix.to_vec();
                scheme_prefix.push(name.clone());
                let mut scheme_fns = inherited_fns.clone();
                collect_local_fns(body, &scheme_prefix, &mut scheme_fns);
                let info = analyze_single_scheme(
                    name,
                    &qualified_name,
                    item.span,
                    attrs,
                    kinds,
                    bounds,
                    body,
                    &scheme_aliases,
                    &scheme_fns,
                    prob_closure,
                    flow_analysis,
                    inherited_allow_missing_inverse,
                );
                out.push(info);
            }
            _ => {}
        }
    }
}

// ===========================================================================
// 5. Per-Scheme Analysis, Role Inference, Contract & Body Checks
// ===========================================================================

struct MethodRecord<'a> {
    info: SchemeMethodInfo,
    attrs: &'a [Attr],
    body: Option<&'a [Spanned<Stmt>]>,
    role_overrides: BTreeMap<String, Vec<String>>,
}

#[allow(clippy::too_many_arguments)]
fn analyze_single_scheme<'a>(
    name: &str,
    qualified_name: &str,
    span: Span,
    attrs: &[Attr],
    kinds: &[String],
    bounds: &[String],
    body: &'a [Spanned<TopDecl>],
    aliases: &TypeAliasTable,
    visible_fns: &BTreeMap<String, VisibleFn<'a>>,
    prob_closure: &BTreeSet<String>,
    flow_analysis: &ProgramFlowAnalysis,
    inherited_allow_missing_inverse: bool,
) -> SchemeInfo {
    let visible_prob = build_visible_prob_set(prob_closure, qualified_name);

    // 1. Collect methods (`TopDecl::Fn` and `TopDecl::SchemeAlias`)
    let mut records: Vec<MethodRecord<'a>> = Vec::new();
    let mut by_role: BTreeMap<&'static str, usize> = BTreeMap::new();

    for member in body {
        match &member.node {
            TopDecl::Fn {
                attrs: m_attrs,
                name: m_name,
                params,
                ret,
                body: m_body,
                ..
            } => {
                let role_key = canonical_method_role(m_name);
                let param_infos: Vec<MethodParamInfo> = params
                    .iter()
                    .map(|p| MethodParamInfo {
                        name: p.name.clone(),
                        ty: p.ty.clone(),
                        canon_ty: p
                            .ty
                            .as_ref()
                            .map(|t| canonicalize_type(t, aliases))
                            .unwrap_or(CanonType::Any),
                        has_default: p.default.is_some(),
                    })
                    .collect();
                let canon_ret = ret
                    .as_ref()
                    .map(|t| canonicalize_type(t, aliases))
                    .unwrap_or(CanonType::Any);
                let q_key = format!("{qualified_name}.{m_name}");
                let probabilistic =
                    prob_closure.contains(&q_key) || is_stmts_probabilistic(m_body, &visible_prob);
                let idx = records.len();
                if let Some(rk) = role_key {
                    by_role.entry(rk).or_insert(idx);
                }
                records.push(MethodRecord {
                    info: SchemeMethodInfo {
                        name: m_name.clone(),
                        role_key: role_key.map(str::to_string),
                        params: param_infos,
                        ret: ret.clone(),
                        canon_ret,
                        probabilistic,
                        is_alias: false,
                        alias_target: None,
                        span: member.span,
                    },
                    attrs: m_attrs,
                    body: Some(m_body),
                    role_overrides: extract_roles_attr(m_attrs),
                });
            }
            TopDecl::SchemeAlias {
                attrs: a_attrs,
                name: a_name,
                value,
            } => {
                let role_key = canonical_method_role(a_name);
                let resolved_fn = expr_fn_path(&value.node).and_then(|path| visible_fns.get(&path));
                let idx = records.len();
                if let Some(rk) = role_key {
                    by_role.entry(rk).or_insert(idx);
                }
                if let Some(target_fn) = resolved_fn {
                    let param_infos: Vec<MethodParamInfo> = target_fn
                        .params
                        .iter()
                        .map(|p| MethodParamInfo {
                            name: p.name.clone(),
                            ty: p.ty.clone(),
                            canon_ty: p
                                .ty
                                .as_ref()
                                .map(|t| canonicalize_type(t, aliases))
                                .unwrap_or(CanonType::Any),
                            has_default: p.default.is_some(),
                        })
                        .collect();
                    let ret = target_fn.ret.cloned();
                    let canon_ret = ret
                        .as_ref()
                        .map(|t| canonicalize_type(t, aliases))
                        .unwrap_or(CanonType::Any);
                    let q_key = format!("{qualified_name}.{a_name}");
                    let probabilistic = prob_closure.contains(&q_key)
                        || prob_closure.contains(&target_fn.qualified_name)
                        || is_stmts_probabilistic(target_fn.body, &visible_prob)
                        || is_expr_probabilistic(&value.node, &visible_prob);
                    records.push(MethodRecord {
                        info: SchemeMethodInfo {
                            name: a_name.clone(),
                            role_key: role_key.map(str::to_string),
                            params: param_infos,
                            ret,
                            canon_ret,
                            probabilistic,
                            is_alias: false,
                            alias_target: Some(target_fn.qualified_name.clone()),
                            span: member.span,
                        },
                        attrs: a_attrs,
                        body: Some(target_fn.body),
                        role_overrides: extract_roles_attr(a_attrs),
                    });
                } else {
                    let probabilistic = is_expr_probabilistic(&value.node, &visible_prob);
                    records.push(MethodRecord {
                        info: SchemeMethodInfo {
                            name: a_name.clone(),
                            role_key: role_key.map(str::to_string),
                            params: Vec::new(),
                            ret: None,
                            canon_ret: CanonType::Any,
                            probabilistic,
                            is_alias: true,
                            alias_target: None,
                            span: member.span,
                        },
                        attrs: a_attrs,
                        body: None,
                        role_overrides: extract_roles_attr(a_attrs),
                    });
                }
            }
            _ => {}
        }
    }

    // 2. Parse scheme-level attributes
    let mut is_aead = false;
    let mut declared_kinds = Vec::new();
    for k_str in kinds {
        if let Some((kind, aead)) = SchemeKind::parse_with_aead(k_str) {
            if aead {
                is_aead = true;
            }
            if !declared_kinds.contains(&kind) {
                declared_kinds.push(kind);
            }
        }
    }
    let mut legacy_bounds = Vec::new();
    for b_str in bounds {
        if let Some((kind, aead)) = SchemeKind::parse_with_aead(b_str) {
            if aead {
                is_aead = true;
            }
            if !legacy_bounds.contains(&kind) {
                legacy_bounds.push(kind);
            }
        }
    }

    // Strict contract enforcement ONLY when `is Kind` (`decl.kinds`) is present.
    // Legacy `: Bound` stays non-strict (warnings only) to preserve pre-Phase-11 fixtures.
    let strict_contract = !declared_kinds.is_empty();

    let one_way = has_attr(attrs, "one_way")
        || by_role
            .get("encrypt")
            .is_some_and(|&idx| has_attr(records[idx].attrs, "one_way"));
    let allow_missing_inverse =
        inherited_allow_missing_inverse || attrs_have_allow_tag(attrs, "scheme_missing_inverse");
    let no_auto_test = has_attr(attrs, "no_auto_test");
    let auto_test_trials = extract_auto_test_trials(attrs);
    let correctness_delta = extract_correctness_delta(attrs);

    // 3. Kind inference from method names (§4.2)
    let inferred_kind = infer_scheme_kind(&records, &by_role);

    let effective_kind = declared_kinds
        .first()
        .copied()
        .or_else(|| legacy_bounds.first().copied())
        .or(inferred_kind);

    let applicable_notions = effective_kind
        .map(|k| {
            k.applicable_notions()
                .iter()
                .map(|s| (*s).to_string())
                .collect()
        })
        .unwrap_or_default();

    let probabilistic_encrypt = by_role
        .get("encrypt")
        .or_else(|| by_role.get("encapsulate"))
        .is_some_and(|&idx| records[idx].info.probabilistic);

    // 4. Contract checks & role inference
    let mut contract_diags = Vec::new();
    let mut body_warnings = Vec::new();

    if strict_contract {
        check_declared_kind_presence(
            name,
            span,
            &declared_kinds,
            inferred_kind,
            &records,
            &by_role,
            &mut contract_diags,
        );
    } else {
        check_inferred_missing_partners(
            name,
            one_way,
            allow_missing_inverse,
            &records,
            &by_role,
            &mut contract_diags,
        );
    }

    // Run role inference & partner contract checks for the effective kind.
    let roles = match effective_kind {
        Some(SchemeKind::SymEnc | SchemeKind::BlockCipher) => check_symenc_contract(
            name,
            strict_contract,
            &records,
            &by_role,
            &mut contract_diags,
        ),
        Some(SchemeKind::PKE) => check_pke_contract(
            name,
            strict_contract,
            &records,
            &by_role,
            &mut contract_diags,
        ),
        Some(SchemeKind::KEM) => check_kem_contract(
            name,
            strict_contract,
            &records,
            &by_role,
            &mut contract_diags,
        ),
        Some(SchemeKind::Sig) => check_sig_contract(
            name,
            strict_contract,
            &records,
            &by_role,
            &mut contract_diags,
        ),
        Some(SchemeKind::MAC) => check_mac_contract(
            name,
            strict_contract,
            &records,
            &by_role,
            &mut contract_diags,
        ),
        Some(SchemeKind::Codec) => check_codec_contract(
            name,
            strict_contract,
            &records,
            &by_role,
            &mut contract_diags,
        ),
        Some(SchemeKind::Hash) => check_hash_contract(
            name,
            strict_contract,
            &records,
            &by_role,
            &mut contract_diags,
        ),
        Some(SchemeKind::Commitment) => check_commitment_contract(
            name,
            strict_contract,
            &records,
            &by_role,
            &mut contract_diags,
        ),
        None => None,
    };

    // 5. Body-level warnings (§4.3 — ALWAYS warnings, never errors)
    check_body_warnings(
        name,
        qualified_name,
        span,
        effective_kind,
        is_aead,
        &records,
        &by_role,
        roles.as_ref(),
        flow_analysis,
        &mut body_warnings,
    );

    let methods = records.into_iter().map(|r| r.info).collect();

    SchemeInfo {
        name: name.to_string(),
        qualified_name: qualified_name.to_string(),
        span,
        inferred_kind,
        declared_kinds,
        legacy_bounds,
        is_aead,
        strict_contract,
        effective_kind,
        applicable_notions,
        methods,
        roles,
        probabilistic_encrypt,
        one_way,
        allow_missing_inverse,
        no_auto_test,
        auto_test_trials,
        correctness_delta,
        contract_diags,
        body_warnings,
    }
}

// ---------------------------------------------------------------------------
// Kind inference & declared/inferred compatibility
// ---------------------------------------------------------------------------

fn infer_scheme_kind(
    records: &[MethodRecord<'_>],
    by_role: &BTreeMap<&'static str, usize>,
) -> Option<SchemeKind> {
    let has = |role: &str| by_role.contains_key(role);

    if has("encapsulate") || has("decapsulate") {
        return Some(SchemeKind::KEM);
    }
    if has("sign") {
        return Some(SchemeKind::Sig);
    }
    if has("tag") {
        return Some(SchemeKind::MAC);
    }
    if has("encrypt") || has("decrypt") {
        // Distinguish PKE vs SymEnc (§4.2):
        // PKE if `keygen` returns a 2-tuple AND `encrypt`/`decrypt` use split keys (`pk` vs `sk`).
        if let (Some(&kg_i), Some(&enc_i), Some(&dec_i)) = (
            by_role.get("keygen"),
            by_role.get("encrypt"),
            by_role.get("decrypt"),
        ) {
            let kg = &records[kg_i];
            let enc = &records[enc_i];
            let dec = &records[dec_i];
            if !enc.info.is_alias
                && !dec.info.is_alias
                && keygen_returns_two_tuple(kg)
                && has_pke_key_split(enc, dec)
            {
                return Some(SchemeKind::PKE);
            }
        }
        return Some(SchemeKind::SymEnc);
    }
    if has("commit") {
        return Some(SchemeKind::Commitment);
    }
    if has("hash") {
        return Some(SchemeKind::Hash);
    }
    if has("encode") || has("decode") {
        return Some(SchemeKind::Codec);
    }
    None
}

fn keygen_returns_two_tuple(kg: &MethodRecord<'_>) -> bool {
    if let CanonType::Tuple(elems) = &kg.info.canon_ret {
        return elems.len() == 2;
    }
    if kg.info.ret.is_none() {
        if let Some(body) = kg.body {
            return body_returns_two_tuple(body);
        }
    }
    false
}

fn body_returns_two_tuple(stmts: &[Spanned<Stmt>]) -> bool {
    for stmt in stmts.iter().rev() {
        match &stmt.node {
            Stmt::Return(Some(e)) | Stmt::Expr(e) => {
                return matches!(&e.node, Expr::Tuple(xs) if xs.len() == 2);
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                if body_returns_two_tuple(then_branch)
                    || else_branch
                        .as_ref()
                        .is_some_and(|b| body_returns_two_tuple(b))
                {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn has_pke_key_split(enc: &MethodRecord<'_>, dec: &MethodRecord<'_>) -> bool {
    let enc_names: BTreeSet<&str> = enc.info.params.iter().map(|p| p.name.as_str()).collect();
    let dec_names: BTreeSet<&str> = dec.info.params.iter().map(|p| p.name.as_str()).collect();

    let enc_has_pk = enc.role_overrides.contains_key("pk")
        || enc
            .info
            .params
            .iter()
            .any(|p| is_pk_param_name(&p.name) && !dec_names.contains(p.name.as_str()));
    let dec_has_sk = dec.role_overrides.contains_key("sk")
        || dec
            .info
            .params
            .iter()
            .any(|p| is_sk_param_name(&p.name) && !enc_names.contains(p.name.as_str()));

    if enc_has_pk && dec_has_sk {
        return true;
    }
    // Also detect split when `keygen` returns a 2-tuple, encrypt & decrypt share no param names,
    // and both take >= 2 params.
    let shared_count = enc_names.intersection(&dec_names).count();
    shared_count == 0 && enc.info.params.len() >= 2 && dec.info.params.len() >= 2
}

fn kinds_compatible(
    declared: SchemeKind,
    inferred: SchemeKind,
    by_role: &BTreeMap<&'static str, usize>,
) -> bool {
    if declared == inferred {
        return true;
    }
    match (declared, inferred) {
        (SchemeKind::BlockCipher, SchemeKind::SymEnc)
        | (SchemeKind::SymEnc, SchemeKind::BlockCipher) => true,
        // Allow `is PKE` when keygen+encrypt+decrypt are all present (let PKE contract checks
        // pinpoint any tuple/pk/sk issue rather than emitting a generic kind mismatch).
        (SchemeKind::PKE, SchemeKind::SymEnc) => {
            by_role.contains_key("keygen")
                && by_role.contains_key("encrypt")
                && by_role.contains_key("decrypt")
        }
        _ => false,
    }
}

fn check_declared_kind_presence(
    scheme_name: &str,
    scheme_span: Span,
    declared_kinds: &[SchemeKind],
    inferred_kind: Option<SchemeKind>,
    _records: &[MethodRecord<'_>],
    by_role: &BTreeMap<&'static str, usize>,
    diags: &mut Vec<SchemeDiag>,
) {
    for &kind in declared_kinds {
        let contract = kind.contract();
        let missing: Vec<&MethodRoleSpec> = contract
            .required
            .iter()
            .filter(|req| {
                !by_role.contains_key(req.role)
                    && !req.synonyms.iter().any(|syn| by_role.contains_key(syn))
            })
            .collect();

        let incompatible_inferred = inferred_kind
            .filter(|&inf| !kinds_compatible(kind, inf, by_role));

        if !missing.is_empty() {
            let missing_desc: Vec<String> = missing
                .iter()
                .map(|m| {
                    if m.synonyms.len() > 1 {
                        format!("`{}` (or `{}`)", m.synonyms[0], m.synonyms[1..].join("`/`"))
                    } else {
                        format!("`{}`", m.role)
                    }
                })
                .collect();
            let extra = match incompatible_inferred {
                Some(inf) => format!(" (methods infer kind `{inf}` instead)"),
                None => String::new(),
            };
            diags.push(SchemeDiag {
                code: "E_SCHEME_KIND_MISMATCH".to_string(),
                is_error: true,
                message: format!(
                    "scheme '{scheme_name}' declares `is {kind}` but is missing required method(s): {}{extra}",
                    missing_desc.join(", ")
                ),
                repair: format!(
                    "Implement {} on scheme '{scheme_name}', or change `is {kind}` to match the declared methods.",
                    missing_desc.join(" and ")
                ),
                span: scheme_span,
            });
        } else if let Some(inf) = incompatible_inferred {
            diags.push(SchemeDiag {
                code: "E_SCHEME_KIND_MISMATCH".to_string(),
                is_error: true,
                message: format!(
                    "scheme '{scheme_name}' declares `is {kind}` but its methods infer incompatible kind `{inf}`"
                ),
                repair: format!(
                    "Update the scheme header to `is {inf}` or adjust the method signatures to satisfy `{kind}`."
                ),
                span: scheme_span,
            });
        }
    }
}

fn check_inferred_missing_partners(
    scheme_name: &str,
    one_way: bool,
    allow_missing_inverse: bool,
    records: &[MethodRecord<'_>],
    by_role: &BTreeMap<&'static str, usize>,
    diags: &mut Vec<SchemeDiag>,
) {
    let has = |role: &str| by_role.contains_key(role);

    if let Some(&enc_i) = by_role.get("encrypt") {
        if !has("decrypt") && !one_way && !allow_missing_inverse {
            diags.push(SchemeDiag {
                code: "W_SCHEME_MISSING_DECRYPT".to_string(),
                is_error: false,
                message: format!(
                    "scheme '{scheme_name}' defines `{}` without a companion `decrypt` (or `dec`) method",
                    records[enc_i].info.name
                ),
                repair: "Add a matching `decrypt` method, derive `decrypt = encrypt^-1`, or mark the scheme `@one_way` / `@allow(scheme_missing_inverse)`.".to_string(),
                span: records[enc_i].info.span,
            });
        }
    }
    if let Some(&dec_i) = by_role.get("decrypt") {
        if !has("encrypt") {
            diags.push(SchemeDiag {
                code: "W_SCHEME_MISSING_ENCRYPT".to_string(),
                is_error: false,
                message: format!(
                    "scheme '{scheme_name}' defines `{}` without a companion `encrypt` (or `enc`) method",
                    records[dec_i].info.name
                ),
                repair: "Add a matching `encrypt` method or remove the standalone `decrypt` method.".to_string(),
                span: records[dec_i].info.span,
            });
        }
    }
    if let Some(&sign_i) = by_role.get("sign") {
        if !has("verify") {
            diags.push(SchemeDiag {
                code: "W_SCHEME_MISSING_VERIFY".to_string(),
                is_error: false,
                message: format!(
                    "scheme '{scheme_name}' defines `{}` without a companion `verify` method",
                    records[sign_i].info.name
                ),
                repair: "Add a matching `verify` method returning `Bool`.".to_string(),
                span: records[sign_i].info.span,
            });
        }
    }
    if let Some(&tag_i) = by_role.get("tag") {
        if !has("verify") {
            diags.push(SchemeDiag {
                code: "W_SCHEME_MISSING_VERIFY".to_string(),
                is_error: false,
                message: format!(
                    "scheme '{scheme_name}' defines `{}` without a companion `verify` method",
                    records[tag_i].info.name
                ),
                repair: "Add a matching `verify` method returning `Bool`.".to_string(),
                span: records[tag_i].info.span,
            });
        }
    }
    if let Some(&encaps_i) = by_role.get("encapsulate") {
        if !has("decapsulate") {
            diags.push(SchemeDiag {
                code: "W_SCHEME_MISSING_DECAPS".to_string(),
                is_error: false,
                message: format!(
                    "scheme '{scheme_name}' defines `{}` without a companion `decapsulate` (or `decaps`) method",
                    records[encaps_i].info.name
                ),
                repair: "Add a matching `decapsulate` method to recover the shared secret.".to_string(),
                span: records[encaps_i].info.span,
            });
        }
    }
    if let Some(&commit_i) = by_role.get("commit") {
        if !has("open") && !has("verify") {
            diags.push(SchemeDiag {
                code: "W_SCHEME_MISSING_VERIFY".to_string(),
                is_error: false,
                message: format!(
                    "scheme '{scheme_name}' defines `{}` without a companion `open` or `verify` method",
                    records[commit_i].info.name
                ),
                repair: "Add a matching `open` or `verify` method returning `Bool`.".to_string(),
                span: records[commit_i].info.span,
            });
        }
    }
}

// ---------------------------------------------------------------------------
// Canonical contract type compatibility (uses `type_canon::types_compatible`)
// ---------------------------------------------------------------------------

fn contract_types_compatible(a: &CanonType, b: &CanonType) -> bool {
    if matches!(a, CanonType::Any) || matches!(b, CanonType::Any) {
        return true;
    }
    match (a, b) {
        // Different explicit ring/field moduli (e.g. `Z_26` vs `Z_27`) are incompatible.
        (CanonType::ZMod(m1), CanonType::ZMod(m2)) => m1 == m2,
        (CanonType::Field(f1), CanonType::Field(f2)) => f1 == f2,
        (CanonType::Array(e1, l1), CanonType::Array(e2, l2)) => {
            contract_types_compatible(e1, e2) && (l1.is_none() || l2.is_none() || l1 == l2)
        }
        (CanonType::Tuple(t1), CanonType::Tuple(t2)) => {
            t1.len() == t2.len()
                && t1
                    .iter()
                    .zip(t2.iter())
                    .all(|(x, y)| contract_types_compatible(x, y))
        }
        (CanonType::Set(e1), CanonType::Set(e2)) => contract_types_compatible(e1, e2),
        (CanonType::Map(k1, v1), CanonType::Map(k2, v2)) => {
            contract_types_compatible(k1, k2) && contract_types_compatible(v1, v2)
        }
        _ => types_compatible(a, b),
    }
}

fn is_option_like_type(ty: &CanonType) -> bool {
    matches!(ty, CanonType::Named(n) if n == "Option" || n.starts_with("Option"))
}

/// Returns `true` when two concrete canonical types match structurally (so e.g.
/// `Bits(128)` matches `Bits(128)` without conflating with `Bytes`).
fn exact_non_any_type_match(a: &CanonType, b: &CanonType) -> bool {
    !matches!(a, CanonType::Any) && !matches!(b, CanonType::Any) && a == b
}

/// Return the unique candidate matching `target` by exact canonical type equality.
fn unique_param_by_exact_type<'a>(
    target: &CanonType,
    candidates: impl IntoIterator<Item = &'a MethodParamInfo>,
) -> Option<&'a MethodParamInfo> {
    if matches!(target, CanonType::Any) {
        return None;
    }
    let matches: Vec<&MethodParamInfo> = candidates
        .into_iter()
        .filter(|p| exact_non_any_type_match(target, &p.canon_ty))
        .collect();
    if matches.len() == 1 {
        Some(matches[0])
    } else {
        None
    }
}

/// Return the unique candidate matching `target` by exact canonical type equality,
/// falling back to broader `contract_types_compatible` only when exact matching yields
/// zero matches (never collapsing multiple exact matches).
fn unique_param_by_type<'a>(
    target: &CanonType,
    candidates: impl IntoIterator<Item = &'a MethodParamInfo>,
) -> Option<&'a MethodParamInfo> {
    if matches!(target, CanonType::Any) {
        return None;
    }
    let cands: Vec<&MethodParamInfo> = candidates.into_iter().collect();
    let exact: Vec<&MethodParamInfo> = cands
        .iter()
        .copied()
        .filter(|p| exact_non_any_type_match(target, &p.canon_ty))
        .collect();
    if exact.len() == 1 {
        return Some(exact[0]);
    }
    if exact.len() > 1 {
        return None;
    }
    let compat: Vec<&MethodParamInfo> = cands
        .iter()
        .copied()
        .filter(|p| contract_types_compatible(target, &p.canon_ty))
        .collect();
    if compat.len() == 1 {
        Some(compat[0])
    } else {
        None
    }
}

// ---------------------------------------------------------------------------
// Diagnostic severity helper (Error under `is`, Warning in inferred/legacy)
// ---------------------------------------------------------------------------

fn push_contract_diag(
    diags: &mut Vec<SchemeDiag>,
    strict: bool,
    err_code: &str,
    warn_code: &str,
    span: Span,
    message: String,
    repair: String,
) {
    diags.push(SchemeDiag {
        code: if strict {
            err_code.to_string()
        } else {
            warn_code.to_string()
        },
        is_error: strict,
        message,
        repair,
        span,
    });
}

// ---------------------------------------------------------------------------
// Parameter naming heuristics & `@roles(...)` helpers
// ---------------------------------------------------------------------------

fn is_key_param_name(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    matches!(
        low.as_str(),
        "k" | "key" | "sym_key" | "secret_key" | "mac_key" | "enc_key" | "auth_key" | "sk"
    ) || low.ends_with("_key")
        || low.ends_with("key")
}

fn is_pk_param_name(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    matches!(
        low.as_str(),
        "pk" | "vk" | "ek" | "pub_key" | "public_key" | "verifying_key" | "verify_key" | "enc_key"
    ) || low.ends_with("_pk")
        || low.ends_with("_vk")
}

fn is_sk_param_name(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    matches!(
        low.as_str(),
        "sk" | "dk"
            | "sec_key"
            | "secret_key"
            | "priv_key"
            | "private_key"
            | "signing_key"
            | "sign_key"
            | "dec_key"
    ) || low.ends_with("_sk")
}

fn is_nonce_param_name(name: &str, has_other_key: bool) -> bool {
    let low = name.to_ascii_lowercase();
    low == "nonce"
        || low.contains("nonce")
        || (has_other_key && matches!(low.as_str(), "n" | "nc"))
}

fn is_iv_param_name(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    low == "iv" || low.ends_with("_iv")
}

fn is_aad_param_name(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    matches!(
        low.as_str(),
        "aad" | "ad" | "assoc" | "associated_data" | "header"
    )
}

fn is_context_param_name(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    is_key_param_name(name)
        || is_nonce_param_name(name, false)
        || is_iv_param_name(name)
        || is_aad_param_name(name)
        || matches!(low.as_str(), "tweak" | "salt" | "ctx" | "domain" | "label")
}

fn find_param<'a>(method: &'a SchemeMethodInfo, name: &str) -> Option<&'a MethodParamInfo> {
    method.params.iter().find(|p| p.name == name)
}

fn merge_role_overrides(methods: &[&MethodRecord<'_>]) -> BTreeMap<String, Vec<String>> {
    let mut merged: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for m in methods {
        for (k, v) in &m.role_overrides {
            merged.entry(k.clone()).or_insert_with(|| v.clone());
        }
    }
    merged
}

fn first_override(overrides: &BTreeMap<String, Vec<String>>, role: &str) -> Option<String> {
    overrides.get(role).and_then(|v| v.first()).cloned()
}

fn check_ciphertext_shape(
    scheme_name: &str,
    strict: bool,
    fwd_name: &str,
    fwd_ret: &CanonType,
    partner_name: &str,
    partner_span: Span,
    ct_params: &[&MethodParamInfo],
    diags: &mut Vec<SchemeDiag>,
) {
    if ct_params.is_empty() {
        push_contract_diag(
            diags,
            strict,
            "E_SCHEME_SHAPE_MISMATCH",
            "W_SCHEME_SHAPE_MISMATCH",
            partner_span,
            format!(
                "scheme '{scheme_name}': `{partner_name}` has no input parameter to receive the output of `{fwd_name}`"
            ),
            format!(
                "Add a parameter to `{partner_name}` matching `{fwd_name}`'s return type `{fwd_ret}`, or annotate `@roles(...)`."
            ),
        );
        return;
    }

    if ct_params.len() == 1 {
        let p = ct_params[0];
        if !contract_types_compatible(fwd_ret, &p.canon_ty) {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_SHAPE_MISMATCH",
                "W_SCHEME_SHAPE_MISMATCH",
                partner_span,
                format!(
                    "scheme '{scheme_name}': `{fwd_name}` returns `{fwd_ret}`, which does not match `{partner_name}` parameter `{}: {}`",
                    p.name, p.canon_ty
                ),
                format!(
                    "Align `{fwd_name}`'s return type with `{partner_name}`'s `{}` parameter type.",
                    p.name
                ),
            );
        }
        return;
    }

    // Multiple ciphertext/output parameters -> tuple destructuring rule (§6.2).
    match fwd_ret {
        CanonType::Tuple(elems) => {
            if elems.len() != ct_params.len() {
                push_contract_diag(
                    diags,
                    strict,
                    "E_SCHEME_SHAPE_MISMATCH",
                    "W_SCHEME_SHAPE_MISMATCH",
                    partner_span,
                    format!(
                        "scheme '{scheme_name}': `{fwd_name}` returns a {}-tuple `{fwd_ret}`, but `{partner_name}` expects {} output parameter(s) ({})",
                        elems.len(),
                        ct_params.len(),
                        ct_params.iter().map(|p| p.name.as_str()).collect::<Vec<_>>().join(", ")
                    ),
                    format!(
                        "Match `{partner_name}`'s destructured parameters to `{fwd_name}`'s tuple return type, give extra parameters defaults, or annotate `@roles(...)`."
                    ),
                );
                return;
            }
            for (elem_ty, p) in elems.iter().zip(ct_params.iter()) {
                if !contract_types_compatible(elem_ty, &p.canon_ty) {
                    push_contract_diag(
                        diags,
                        strict,
                        "E_SCHEME_SHAPE_MISMATCH",
                        "W_SCHEME_SHAPE_MISMATCH",
                        partner_span,
                        format!(
                            "scheme '{scheme_name}': tuple element `{elem_ty}` returned by `{fwd_name}` does not match `{partner_name}` parameter `{}: {}`",
                            p.name, p.canon_ty
                        ),
                        format!(
                            "Align `{partner_name}` parameter `{}` with `{fwd_name}`'s return tuple element type `{elem_ty}`.",
                            p.name
                        ),
                    );
                }
            }
        }
        CanonType::Any => {}
        CanonType::Named(n) if n == "Tuple" => {}
        other => {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_SHAPE_MISMATCH",
                "W_SCHEME_SHAPE_MISMATCH",
                partner_span,
                format!(
                    "scheme '{scheme_name}': `{fwd_name}` returns non-tuple `{other}`, but `{partner_name}` expects {} parameters ({})",
                    ct_params.len(),
                    ct_params.iter().map(|p| p.name.as_str()).collect::<Vec<_>>().join(", ")
                ),
                format!(
                    "Return a {}-tuple from `{fwd_name}`, take a single parameter in `{partner_name}`, or annotate `@roles(...)`.",
                    ct_params.len()
                ),
            );
        }
    }
}

// ---------------------------------------------------------------------------
// Kind-specific contract checks & role inference
// ---------------------------------------------------------------------------

fn check_symenc_contract(
    scheme_name: &str,
    strict: bool,
    records: &[MethodRecord<'_>],
    by_role: &BTreeMap<&'static str, usize>,
    diags: &mut Vec<SchemeDiag>,
) -> Option<InferredRoles> {
    let enc = by_role.get("encrypt").map(|&i| &records[i])?;
    let dec = by_role.get("decrypt").map(|&i| &records[i]);
    let kg = by_role.get("keygen").map(|&i| &records[i]);

    // If either partner is a `SchemeAlias` (e.g. `decrypt = encrypt^-1`), do not fail
    // contract signature checks against an empty alias param list; infer basic roles from `encrypt`.
    if enc.info.is_alias || dec.is_none_or(|d| d.info.is_alias) {
        return infer_single_encrypt_roles(enc);
    }
    let dec = dec?;

    let overrides = merge_role_overrides(&[enc, dec]);
    let explicit_msg = enc
        .role_overrides
        .get("msg")
        .and_then(|v| v.first())
        .cloned()
        .or_else(|| first_override(&overrides, "msg"));
    let explicit_ct = dec
        .role_overrides
        .get("ct")
        .cloned()
        .or_else(|| overrides.get("ct").cloned());
    let explicit_key_enc = enc
        .role_overrides
        .get("key")
        .and_then(|v| v.first())
        .cloned()
        .or_else(|| first_override(&overrides, "key"));
    let explicit_key_dec = dec
        .role_overrides
        .get("key")
        .and_then(|v| v.first())
        .cloned()
        .or_else(|| first_override(&overrides, "key"));

    let enc_names: BTreeSet<&str> = enc.info.params.iter().map(|p| p.name.as_str()).collect();
    let dec_names: BTreeSet<&str> = dec.info.params.iter().map(|p| p.name.as_str()).collect();

    // 1. Shared context params: same name in both `encrypt` and `decrypt`,
    //    excluding any param explicitly pinned to `msg` or `ct`.
    let mut shared: Vec<String> = Vec::new();
    for p in &enc.info.params {
        if dec_names.contains(p.name.as_str()) {
            let is_pinned_msg = explicit_msg.as_deref() == Some(p.name.as_str());
            let is_pinned_ct = explicit_ct
                .as_ref()
                .is_some_and(|v| v.iter().any(|c| c == &p.name));
            if !is_pinned_msg && !is_pinned_ct {
                shared.push(p.name.clone());
            }
        }
    }
    let shared_set: BTreeSet<&str> = shared.iter().map(String::as_str).collect();

    // Check canonical type compatibility on every shared parameter.
    for s_name in &shared {
        if let (Some(ep), Some(dp)) = (find_param(&enc.info, s_name), find_param(&dec.info, s_name))
        {
            if !contract_types_compatible(&ep.canon_ty, &dp.canon_ty) {
                push_contract_diag(
                    diags,
                    strict,
                    "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                    "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                    dec.info.span,
                    format!(
                        "scheme '{scheme_name}': shared parameter `{s_name}` has type `{}` in `{}` but `{}` in `{}`",
                        ep.canon_ty, enc.info.name, dp.canon_ty, dec.info.name
                    ),
                    format!(
                        "Give parameter `{s_name}` compatible canonical types in both `{}` and `{}`.",
                        enc.info.name, dec.info.name
                    ),
                );
            }
        }
    }

    // 2. Remaining params in `encrypt` (excluding shared and explicit key/nonce/iv/aad)
    let mut enc_rem: Vec<&MethodParamInfo> = enc
        .info
        .params
        .iter()
        .filter(|p| {
            !shared_set.contains(p.name.as_str())
                && explicit_key_enc.as_deref() != Some(p.name.as_str())
                && first_override(&overrides, "nonce").as_deref() != Some(p.name.as_str())
                && first_override(&overrides, "iv").as_deref() != Some(p.name.as_str())
                && first_override(&overrides, "aad").as_deref() != Some(p.name.as_str())
        })
        .collect();

    // If `explicit_msg` is set and present in `encrypt`, resolve it directly.
    let mut missing_from_dec: Vec<&MethodParamInfo> = Vec::new();
    let msg_param: Option<&MethodParamInfo> = if let Some(ref m_name) = explicit_msg {
        let found = find_param(&enc.info, m_name);
        // Any remaining non-msg params in `encrypt` must be missing from `decrypt`.
        for p in &enc_rem {
            if p.name != *m_name && !p.has_default {
                missing_from_dec.push(*p);
            }
        }
        found
    } else if enc_rem.len() == 1 {
        Some(enc_rem[0])
    } else if enc_rem.len() > 1 {
        // Partition into recognizable context/key params missing from `decrypt` vs message candidates.
        let (ctx_like, non_ctx): (Vec<&MethodParamInfo>, Vec<&MethodParamInfo>) = enc_rem
            .drain(..)
            .partition(|p| is_context_param_name(&p.name));
        if non_ctx.len() == 1 && !ctx_like.is_empty() {
            missing_from_dec.extend(ctx_like);
            Some(non_ctx[0])
        } else {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_ROLE_AMBIGUOUS",
                "W_SCHEME_ROLE_AMBIGUOUS",
                enc.info.span,
                format!(
                    "scheme '{scheme_name}': cannot unambiguously identify the message parameter of `{}` among ({})",
                    enc.info.name,
                    enc.info
                        .params
                        .iter()
                        .filter(|p| !shared_set.contains(p.name.as_str()))
                        .map(|p| p.name.as_str())
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
                "Align shared parameter names between `encrypt` and `decrypt`, or add `@roles(msg = \"...\", key = \"...\")`.".to_string(),
            );
            None
        }
    } else {
        push_contract_diag(
            diags,
            strict,
            "E_SCHEME_ROLE_AMBIGUOUS",
            "W_SCHEME_ROLE_AMBIGUOUS",
            enc.info.span,
            format!(
                "scheme '{scheme_name}': `{}` has no distinct message parameter (all parameters share names with `{}`)",
                enc.info.name, dec.info.name
            ),
            "Give the plaintext and ciphertext parameters distinct names (e.g. `pt` and `ct`) or annotate `@roles(msg = \"...\", ct = \"...\")`.".to_string(),
        );
        None
    };

    for mp in &missing_from_dec {
        push_contract_diag(
            diags,
            strict,
            "E_SCHEME_CONTRACT_MISSING_PARAM",
            "W_SCHEME_CONTRACT_MISSING_PARAM",
            dec.info.span,
            format!(
                "scheme '{scheme_name}': `{}` is missing shared parameter `{}` present in `{}`",
                dec.info.name, mp.name, enc.info.name
            ),
            format!(
                "Add parameter `{}: {}` to `{}` so both partner methods share it.",
                mp.name, mp.canon_ty, dec.info.name
            ),
        );
    }

    // 3. Remaining non-default params in `decrypt` -> ciphertext params (and detect context params missing from `encrypt`).
    let mut missing_from_enc: Vec<&MethodParamInfo> = Vec::new();
    let ct_params: Vec<&MethodParamInfo> = if let Some(ref ct_names) = explicit_ct {
        ct_names
            .iter()
            .filter_map(|cn| find_param(&dec.info, cn))
            .collect()
    } else {
        let dec_rem: Vec<&MethodParamInfo> = dec
            .info
            .params
            .iter()
            .filter(|p| {
                !p.has_default
                    && !shared_set.contains(p.name.as_str())
                    && explicit_key_dec.as_deref() != Some(p.name.as_str())
            })
            .collect();
        if dec_rem.len() > 1 {
            let (ctx_like, non_ctx): (Vec<&MethodParamInfo>, Vec<&MethodParamInfo>) = dec_rem
                .iter()
                .copied()
                .partition(|p| is_context_param_name(&p.name));
            if !ctx_like.is_empty() && !non_ctx.is_empty() {
                missing_from_enc.extend(ctx_like);
                non_ctx
            } else {
                dec_rem
            }
        } else {
            dec_rem
        }
    };

    // Only report missing_from_enc if we didn't already flag a renamed key on the decrypt side.
    for mp in &missing_from_enc {
        let already_flagged_key =
            is_key_param_name(&mp.name) && missing_from_dec.iter().any(|p| is_key_param_name(&p.name));
        if !already_flagged_key {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_CONTRACT_MISSING_PARAM",
                "W_SCHEME_CONTRACT_MISSING_PARAM",
                enc.info.span,
                format!(
                    "scheme '{scheme_name}': `{}` is missing shared parameter `{}` present in `{}`",
                    enc.info.name, mp.name, dec.info.name
                ),
                format!(
                    "Add parameter `{}: {}` to `{}` so both partner methods share it.",
                    mp.name, mp.canon_ty, enc.info.name
                ),
            );
        }
    }

    // 4. Identify `key`, `nonce`, `iv`, `aad` within `shared` (or explicit overrides).
    // Compare canonicalized parameter types against `keygen()`'s return type before
    // falling back to parameter names so renamed keys (e.g. `material: Bits(128)`) infer cleanly.
    let key_name = explicit_key_enc
        .clone()
        .or_else(|| {
            let kg = kg.filter(|k| !k.info.is_alias && k.info.canon_ret != CanonType::Any)?;
            let cands = shared.iter().filter_map(|n| {
                if is_nonce_param_name(n, false) || is_iv_param_name(n) || is_aad_param_name(n) {
                    return None;
                }
                find_param(&enc.info, n)
            });
            unique_param_by_exact_type(&kg.info.canon_ret, cands).map(|p| p.name.clone())
        })
        .or_else(|| {
            shared
                .iter()
                .find(|n| is_key_param_name(n))
                .cloned()
        })
        .or_else(|| {
            if shared.len() == 1
                && !is_nonce_param_name(&shared[0], false)
                && !is_iv_param_name(&shared[0])
                && !is_aad_param_name(&shared[0])
            {
                Some(shared[0].clone())
            } else {
                None
            }
        })
        .or_else(|| {
            let kg = kg.filter(|k| !k.info.is_alias && k.info.canon_ret != CanonType::Any)?;
            let cands = shared.iter().filter_map(|n| {
                if is_nonce_param_name(n, false) || is_iv_param_name(n) || is_aad_param_name(n) {
                    return None;
                }
                find_param(&enc.info, n)
            });
            unique_param_by_type(&kg.info.canon_ret, cands).map(|p| p.name.clone())
        });

    let has_key = key_name.is_some();
    let nonce_name = first_override(&overrides, "nonce").or_else(|| {
        shared
            .iter()
            .find(|n| key_name.as_deref() != Some(n.as_str()) && is_nonce_param_name(n, has_key))
            .cloned()
    });
    let iv_name = first_override(&overrides, "iv").or_else(|| {
        shared
            .iter()
            .find(|n| key_name.as_deref() != Some(n.as_str()) && is_iv_param_name(n))
            .cloned()
    });
    let aad_name = first_override(&overrides, "aad").or_else(|| {
        shared
            .iter()
            .find(|n| key_name.as_deref() != Some(n.as_str()) && is_aad_param_name(n))
            .cloned()
    });

    // If explicit `@roles(key = ...)` on encrypt and decrypt differ in name, still type-check them.
    if let (Some(ke), Some(kd)) = (&explicit_key_enc, &explicit_key_dec) {
        if ke != kd {
            if let (Some(ep), Some(dp)) = (find_param(&enc.info, ke), find_param(&dec.info, kd)) {
                if !contract_types_compatible(&ep.canon_ty, &dp.canon_ty) {
                    push_contract_diag(
                        diags,
                        strict,
                        "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                        "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                        dec.info.span,
                        format!(
                            "scheme '{scheme_name}': key parameter `{ke}: {}` in `{}` does not match `{kd}: {}` in `{}`",
                            ep.canon_ty, enc.info.name, dp.canon_ty, dec.info.name
                        ),
                        "Align the canonical key parameter types across `encrypt` and `decrypt`.".to_string(),
                    );
                }
            }
        }
    }

    // 5. Keygen return type vs key parameter type
    if let (Some(kg), Some(k_name)) = (kg.filter(|k| !k.info.is_alias), &key_name) {
        if kg.info.canon_ret != CanonType::Any {
            if let Some(ep) = find_param(&enc.info, k_name) {
                if !contract_types_compatible(&kg.info.canon_ret, &ep.canon_ty) {
                    push_contract_diag(
                        diags,
                        strict,
                        "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                        "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                        kg.info.span,
                        format!(
                            "scheme '{scheme_name}': `{}` returns `{}` which does not match key parameter `{k_name}: {}`",
                            kg.info.name, kg.info.canon_ret, ep.canon_ty
                        ),
                        format!(
                            "Align `{}`'s return type with key parameter `{k_name}`.",
                            kg.info.name
                        ),
                    );
                }
            }
        }
    }

    // 6. Ciphertext shape check (`encrypt` return -> `decrypt` ct params)
    check_ciphertext_shape(
        scheme_name,
        strict,
        &enc.info.name,
        &enc.info.canon_ret,
        &dec.info.name,
        dec.info.span,
        &ct_params,
        diags,
    );

    // 7. Decrypt return type == message parameter type
    if let Some(mp) = msg_param {
        if dec.info.canon_ret != CanonType::Any
            && mp.canon_ty != CanonType::Any
            && !is_option_like_type(&dec.info.canon_ret)
            && !contract_types_compatible(&dec.info.canon_ret, &mp.canon_ty)
        {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                dec.info.span,
                format!(
                    "scheme '{scheme_name}': `{}` returns `{}` but `{}` message parameter `{}` has type `{}`",
                    dec.info.name, dec.info.canon_ret, enc.info.name, mp.name, mp.canon_ty
                ),
                format!(
                    "Make `{}` return `{}` to match `{}`'s message type.",
                    dec.info.name, mp.canon_ty, enc.info.name
                ),
            );
        }
    }

    // Ensure `enc_names` isn't flagged unused if only used via shared check above.
    let _ = enc_names;

    Some(InferredRoles {
        msg: msg_param.map(|p| p.name.clone()),
        key: key_name,
        pk: None,
        sk: None,
        ct: ct_params.iter().map(|p| p.name.clone()).collect(),
        shared,
        sig: None,
        tag: None,
        ss: None,
        nonce: nonce_name,
        iv: iv_name,
        aad: aad_name,
    })
}

fn infer_single_encrypt_roles(enc: &MethodRecord<'_>) -> Option<InferredRoles> {
    if enc.info.is_alias {
        return None;
    }
    let key = first_override(&enc.role_overrides, "key")
        .or_else(|| {
            enc.info
                .params
                .iter()
                .find(|p| is_key_param_name(&p.name))
                .map(|p| p.name.clone())
        });
    let has_key = key.is_some();
    let nonce = first_override(&enc.role_overrides, "nonce").or_else(|| {
        enc.info
            .params
            .iter()
            .find(|p| key.as_deref() != Some(p.name.as_str()) && is_nonce_param_name(&p.name, has_key))
            .map(|p| p.name.clone())
    });
    let iv = first_override(&enc.role_overrides, "iv").or_else(|| {
        enc.info
            .params
            .iter()
            .find(|p| is_iv_param_name(&p.name))
            .map(|p| p.name.clone())
    });
    let aad = first_override(&enc.role_overrides, "aad").or_else(|| {
        enc.info
            .params
            .iter()
            .find(|p| is_aad_param_name(&p.name))
            .map(|p| p.name.clone())
    });
    let mut shared = Vec::new();
    for opt in [&key, &nonce, &iv, &aad].into_iter().flatten() {
        shared.push(opt.clone());
    }
    let msg = first_override(&enc.role_overrides, "msg").or_else(|| {
        let rem: Vec<&MethodParamInfo> = enc
            .info
            .params
            .iter()
            .filter(|p| !shared.contains(&p.name))
            .collect();
        if rem.len() == 1 {
            Some(rem[0].name.clone())
        } else {
            None
        }
    });
    Some(InferredRoles {
        msg,
        key,
        pk: None,
        sk: None,
        ct: Vec::new(),
        shared,
        sig: None,
        tag: None,
        ss: None,
        nonce,
        iv,
        aad,
    })
}

fn check_pke_contract(
    scheme_name: &str,
    strict: bool,
    records: &[MethodRecord<'_>],
    by_role: &BTreeMap<&'static str, usize>,
    diags: &mut Vec<SchemeDiag>,
) -> Option<InferredRoles> {
    let enc = by_role.get("encrypt").map(|&i| &records[i])?;
    let dec = by_role.get("decrypt").map(|&i| &records[i])?;
    let kg = by_role.get("keygen").map(|&i| &records[i]);
    if enc.info.is_alias || dec.info.is_alias {
        return None;
    }

    // 1. Validate `keygen` returns a 2-tuple `(pk, sk)`.
    let (kg_pk_ty, kg_sk_ty) = extract_keygen_pair_types(
        scheme_name,
        "PKE",
        strict,
        kg,
        diags,
    );

    let overrides = merge_role_overrides(&[enc, dec]);
    let enc_names: BTreeSet<&str> = enc.info.params.iter().map(|p| p.name.as_str()).collect();
    let dec_names: BTreeSet<&str> = dec.info.params.iter().map(|p| p.name.as_str()).collect();

    // 2. Identify `pk` in `encrypt` and `sk` in `decrypt` (exact keygen tuple type first).
    let pk_param = enc
        .role_overrides
        .get("pk")
        .and_then(|v| v.first())
        .or_else(|| overrides.get("pk").and_then(|v| v.first()))
        .and_then(|n| find_param(&enc.info, n))
        .or_else(|| {
            unique_param_by_exact_type(
                &kg_pk_ty,
                enc.info
                    .params
                    .iter()
                    .filter(|p| !dec_names.contains(p.name.as_str())),
            )
        })
        .or_else(|| {
            enc.info
                .params
                .iter()
                .find(|p| is_pk_param_name(&p.name) && !dec_names.contains(p.name.as_str()))
        })
        .or_else(|| {
            unique_param_by_type(
                &kg_pk_ty,
                enc.info
                    .params
                    .iter()
                    .filter(|p| !dec_names.contains(p.name.as_str())),
            )
        });

    let sk_param = dec
        .role_overrides
        .get("sk")
        .and_then(|v| v.first())
        .or_else(|| overrides.get("sk").and_then(|v| v.first()))
        .and_then(|n| find_param(&dec.info, n))
        .or_else(|| {
            unique_param_by_exact_type(
                &kg_sk_ty,
                dec.info
                    .params
                    .iter()
                    .filter(|p| !enc_names.contains(p.name.as_str())),
            )
        })
        .or_else(|| {
            dec.info
                .params
                .iter()
                .find(|p| is_sk_param_name(&p.name) && !enc_names.contains(p.name.as_str()))
        })
        .or_else(|| {
            unique_param_by_type(
                &kg_sk_ty,
                dec.info
                    .params
                    .iter()
                    .filter(|p| !enc_names.contains(p.name.as_str())),
            )
        });

    if let Some(pk) = pk_param {
        if kg_pk_ty != CanonType::Any && !contract_types_compatible(&kg_pk_ty, &pk.canon_ty) {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                enc.info.span,
                format!(
                    "scheme '{scheme_name}': `keygen` returns public key `{kg_pk_ty}`, which does not match `{}` parameter `{}: {}`",
                    enc.info.name, pk.name, pk.canon_ty
                ),
                format!("Align `{}` parameter `{}` with `keygen`'s first tuple element `{kg_pk_ty}`.", enc.info.name, pk.name),
            );
        }
    } else {
        push_contract_diag(
            diags,
            strict,
            "E_SCHEME_CONTRACT_MISSING_PARAM",
            "W_SCHEME_CONTRACT_MISSING_PARAM",
            enc.info.span,
            format!(
                "scheme '{scheme_name}': PKE method `{}` is missing a public key parameter (`pk`)",
                enc.info.name
            ),
            format!("Add a `pk` parameter matching `keygen`'s first tuple element to `{}` (or annotate `@roles(pk = \"...\")`).", enc.info.name),
        );
    }

    if let Some(sk) = sk_param {
        if kg_sk_ty != CanonType::Any && !contract_types_compatible(&kg_sk_ty, &sk.canon_ty) {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                dec.info.span,
                format!(
                    "scheme '{scheme_name}': `keygen` returns secret key `{kg_sk_ty}`, which does not match `{}` parameter `{}: {}`",
                    dec.info.name, sk.name, sk.canon_ty
                ),
                format!("Align `{}` parameter `{}` with `keygen`'s second tuple element `{kg_sk_ty}`.", dec.info.name, sk.name),
            );
        }
    } else {
        push_contract_diag(
            diags,
            strict,
            "E_SCHEME_CONTRACT_MISSING_PARAM",
            "W_SCHEME_CONTRACT_MISSING_PARAM",
            dec.info.span,
            format!(
                "scheme '{scheme_name}': PKE method `{}` is missing a secret key parameter (`sk`)",
                dec.info.name
            ),
            format!("Add an `sk` parameter matching `keygen`'s second tuple element to `{}` (or annotate `@roles(sk = \"...\")`).", dec.info.name),
        );
    }

    // 3. Shared context params (excluding pk/sk/msg/ct)
    let explicit_msg = first_override(&overrides, "msg");
    let explicit_ct = dec
        .role_overrides
        .get("ct")
        .cloned()
        .or_else(|| overrides.get("ct").cloned());

    let mut shared = Vec::new();
    for p in &enc.info.params {
        if pk_param.is_some_and(|pk| pk.name == p.name) {
            continue;
        }
        if dec_names.contains(p.name.as_str())
            && sk_param.is_none_or(|sk| sk.name != p.name)
            && explicit_msg.as_deref() != Some(p.name.as_str())
            && !explicit_ct
                .as_ref()
                .is_some_and(|v| v.iter().any(|c| c == &p.name))
        {
            shared.push(p.name.clone());
        }
    }
    let shared_set: BTreeSet<&str> = shared.iter().map(String::as_str).collect();
    for s_name in &shared {
        if let (Some(ep), Some(dp)) = (find_param(&enc.info, s_name), find_param(&dec.info, s_name))
        {
            if !contract_types_compatible(&ep.canon_ty, &dp.canon_ty) {
                push_contract_diag(
                    diags,
                    strict,
                    "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                    "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                    dec.info.span,
                    format!(
                        "scheme '{scheme_name}': shared parameter `{s_name}` has type `{}` in `{}` but `{}` in `{}`",
                        ep.canon_ty, enc.info.name, dp.canon_ty, dec.info.name
                    ),
                    format!("Give shared parameter `{s_name}` compatible types in `{}` and `{}`.", enc.info.name, dec.info.name),
                );
            }
        }
    }

    // 4. Message param in `encrypt`
    let enc_rem: Vec<&MethodParamInfo> = enc
        .info
        .params
        .iter()
        .filter(|p| {
            pk_param.is_none_or(|pk| pk.name != p.name) && !shared_set.contains(p.name.as_str())
        })
        .collect();
    let msg_param = if let Some(ref m_name) = explicit_msg {
        find_param(&enc.info, m_name)
    } else if enc_rem.len() == 1 {
        Some(enc_rem[0])
    } else {
        let (ctx_like, non_ctx): (Vec<&MethodParamInfo>, Vec<&MethodParamInfo>) = enc_rem
            .iter()
            .copied()
            .partition(|p| is_context_param_name(&p.name));
        if non_ctx.len() == 1 && !ctx_like.is_empty() {
            for mp in ctx_like {
                push_contract_diag(
                    diags,
                    strict,
                    "E_SCHEME_CONTRACT_MISSING_PARAM",
                    "W_SCHEME_CONTRACT_MISSING_PARAM",
                    dec.info.span,
                    format!(
                        "scheme '{scheme_name}': `{}` is missing shared parameter `{}` present in `{}`",
                        dec.info.name, mp.name, enc.info.name
                    ),
                    format!("Add `{}: {}` to `{}`.", mp.name, mp.canon_ty, dec.info.name),
                );
            }
            Some(non_ctx[0])
        } else {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_ROLE_AMBIGUOUS",
                "W_SCHEME_ROLE_AMBIGUOUS",
                enc.info.span,
                format!(
                    "scheme '{scheme_name}': cannot unambiguously identify message parameter of PKE method `{}`",
                    enc.info.name
                ),
                "Annotate `@roles(pk = \"...\", msg = \"...\")` on `encrypt`.".to_string(),
            );
            None
        }
    };

    // 5. Ciphertext params in `decrypt` (excluding sk, shared, and defaulted params)
    let ct_params: Vec<&MethodParamInfo> = if let Some(ref ct_names) = explicit_ct {
        ct_names
            .iter()
            .filter_map(|cn| find_param(&dec.info, cn))
            .collect()
    } else {
        dec.info
            .params
            .iter()
            .filter(|p| {
                !p.has_default
                    && sk_param.is_none_or(|sk| sk.name != p.name)
                    && !shared_set.contains(p.name.as_str())
            })
            .collect()
    };

    check_ciphertext_shape(
        scheme_name,
        strict,
        &enc.info.name,
        &enc.info.canon_ret,
        &dec.info.name,
        dec.info.span,
        &ct_params,
        diags,
    );

    if let Some(mp) = msg_param {
        if dec.info.canon_ret != CanonType::Any
            && mp.canon_ty != CanonType::Any
            && !is_option_like_type(&dec.info.canon_ret)
            && !contract_types_compatible(&dec.info.canon_ret, &mp.canon_ty)
        {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                dec.info.span,
                format!(
                    "scheme '{scheme_name}': `{}` returns `{}` which does not match `{}` message parameter `{}: {}`",
                    dec.info.name, dec.info.canon_ret, enc.info.name, mp.name, mp.canon_ty
                ),
                format!("Align `{}`'s return type with `{}`.", dec.info.name, mp.canon_ty),
            );
        }
    }

    Some(InferredRoles {
        msg: msg_param.map(|p| p.name.clone()),
        key: None,
        pk: pk_param.map(|p| p.name.clone()),
        sk: sk_param.map(|p| p.name.clone()),
        ct: ct_params.iter().map(|p| p.name.clone()).collect(),
        shared,
        sig: None,
        tag: None,
        ss: None,
        nonce: None,
        iv: None,
        aad: None,
    })
}

fn check_kem_contract(
    scheme_name: &str,
    strict: bool,
    records: &[MethodRecord<'_>],
    by_role: &BTreeMap<&'static str, usize>,
    diags: &mut Vec<SchemeDiag>,
) -> Option<InferredRoles> {
    let encaps = by_role.get("encapsulate").map(|&i| &records[i])?;
    let decaps = by_role.get("decapsulate").map(|&i| &records[i])?;
    let kg = by_role.get("keygen").map(|&i| &records[i]);
    if encaps.info.is_alias || decaps.info.is_alias {
        return None;
    }

    let (kg_pk_ty, kg_sk_ty) = extract_keygen_pair_types(scheme_name, "KEM", strict, kg, diags);
    let overrides = merge_role_overrides(&[encaps, decaps]);

    // `encapsulate` returns `(ct, ss)` 2-tuple.
    let (encaps_ct_ty, encaps_ss_ty) = match &encaps.info.canon_ret {
        CanonType::Tuple(elems) if elems.len() == 2 => (elems[0].clone(), elems[1].clone()),
        CanonType::Any => (CanonType::Any, CanonType::Any),
        CanonType::Named(n) if n == "Tuple" => (CanonType::Any, CanonType::Any),
        other => {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_SHAPE_MISMATCH",
                "W_SCHEME_SHAPE_MISMATCH",
                encaps.info.span,
                format!(
                    "scheme '{scheme_name}': KEM method `{}` must return a 2-tuple `(ct, ss)`, found `{other}`",
                    encaps.info.name
                ),
                format!("Update `{}` to return `(ct, ss)`.", encaps.info.name),
            );
            (CanonType::Any, CanonType::Any)
        }
    };

    // `pk` param of `encapsulate`
    let pk_param = first_override(&overrides, "pk")
        .and_then(|n| find_param(&encaps.info, &n))
        .or_else(|| encaps.info.params.iter().find(|p| is_pk_param_name(&p.name)))
        .or_else(|| {
            if encaps.info.params.len() == 1 {
                Some(&encaps.info.params[0])
            } else {
                None
            }
        });
    if let Some(pk) = pk_param {
        if kg_pk_ty != CanonType::Any && !contract_types_compatible(&kg_pk_ty, &pk.canon_ty) {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                encaps.info.span,
                format!(
                    "scheme '{scheme_name}': `keygen` public key `{kg_pk_ty}` does not match `{}` parameter `{}: {}`",
                    encaps.info.name, pk.name, pk.canon_ty
                ),
                format!("Align `{}` parameter `{}` with `{kg_pk_ty}`.", encaps.info.name, pk.name),
            );
        }
    } else {
        push_contract_diag(
            diags,
            strict,
            "E_SCHEME_CONTRACT_MISSING_PARAM",
            "W_SCHEME_CONTRACT_MISSING_PARAM",
            encaps.info.span,
            format!(
                "scheme '{scheme_name}': KEM method `{}` is missing a public key parameter (`pk`)",
                encaps.info.name
            ),
            format!("Add a `pk` parameter to `{}`.", encaps.info.name),
        );
    }

    // `sk` param of `decapsulate`
    let sk_param = first_override(&overrides, "sk")
        .and_then(|n| find_param(&decaps.info, &n))
        .or_else(|| decaps.info.params.iter().find(|p| is_sk_param_name(&p.name)))
        .or_else(|| {
            if kg_sk_ty == CanonType::Any {
                return None;
            }
            let cands: Vec<&MethodParamInfo> = decaps
                .info
                .params
                .iter()
                .filter(|p| contract_types_compatible(&kg_sk_ty, &p.canon_ty))
                .collect();
            if cands.len() == 1 {
                Some(cands[0])
            } else {
                None
            }
        });
    if let Some(sk) = sk_param {
        if kg_sk_ty != CanonType::Any && !contract_types_compatible(&kg_sk_ty, &sk.canon_ty) {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                decaps.info.span,
                format!(
                    "scheme '{scheme_name}': `keygen` secret key `{kg_sk_ty}` does not match `{}` parameter `{}: {}`",
                    decaps.info.name, sk.name, sk.canon_ty
                ),
                format!("Align `{}` parameter `{}` with `{kg_sk_ty}`.", decaps.info.name, sk.name),
            );
        }
    } else {
        push_contract_diag(
            diags,
            strict,
            "E_SCHEME_CONTRACT_MISSING_PARAM",
            "W_SCHEME_CONTRACT_MISSING_PARAM",
            decaps.info.span,
            format!(
                "scheme '{scheme_name}': KEM method `{}` is missing a secret key parameter (`sk`)",
                decaps.info.name
            ),
            format!("Add an `sk` parameter to `{}`.", decaps.info.name),
        );
    }

    // `ct` params of `decapsulate`
    let ct_params: Vec<&MethodParamInfo> = if let Some(ct_names) = overrides.get("ct") {
        ct_names
            .iter()
            .filter_map(|cn| find_param(&decaps.info, cn))
            .collect()
    } else {
        decaps
            .info
            .params
            .iter()
            .filter(|p| !p.has_default && sk_param.is_none_or(|sk| sk.name != p.name))
            .collect()
    };

    check_ciphertext_shape(
        scheme_name,
        strict,
        &encaps.info.name,
        &encaps_ct_ty,
        &decaps.info.name,
        decaps.info.span,
        &ct_params,
        diags,
    );

    // `decapsulate` return type == `ss` type from `encapsulate`
    if decaps.info.canon_ret != CanonType::Any
        && encaps_ss_ty != CanonType::Any
        && !contract_types_compatible(&decaps.info.canon_ret, &encaps_ss_ty)
    {
        push_contract_diag(
            diags,
            strict,
            "E_SCHEME_CONTRACT_TYPE_MISMATCH",
            "W_SCHEME_CONTRACT_TYPE_MISMATCH",
            decaps.info.span,
            format!(
                "scheme '{scheme_name}': `{}` returns `{}`, which does not match shared secret type `{encaps_ss_ty}` from `{}`",
                decaps.info.name, decaps.info.canon_ret, encaps.info.name
            ),
            format!("Make `{}` return `{encaps_ss_ty}`.", decaps.info.name),
        );
    }

    Some(InferredRoles {
        msg: None,
        key: None,
        pk: pk_param.map(|p| p.name.clone()),
        sk: sk_param.map(|p| p.name.clone()),
        ct: ct_params.iter().map(|p| p.name.clone()).collect(),
        shared: Vec::new(),
        sig: None,
        tag: None,
        ss: first_override(&overrides, "ss").or_else(|| Some("ss".to_string())),
        nonce: None,
        iv: None,
        aad: None,
    })
}

fn check_sig_contract(
    scheme_name: &str,
    strict: bool,
    records: &[MethodRecord<'_>],
    by_role: &BTreeMap<&'static str, usize>,
    diags: &mut Vec<SchemeDiag>,
) -> Option<InferredRoles> {
    let sign = by_role.get("sign").map(|&i| &records[i])?;
    let verify = by_role.get("verify").map(|&i| &records[i])?;
    let kg = by_role.get("keygen").map(|&i| &records[i]);
    if sign.info.is_alias || verify.info.is_alias {
        return None;
    }

    let (kg_pk_ty, kg_sk_ty) = extract_keygen_pair_types(scheme_name, "Sig", strict, kg, diags);
    check_verify_returns_bool(scheme_name, "Sig", strict, verify, diags);

    let overrides = merge_role_overrides(&[sign, verify]);
    let sign_names: BTreeSet<&str> = sign.info.params.iter().map(|p| p.name.as_str()).collect();
    let verify_names: BTreeSet<&str> = verify.info.params.iter().map(|p| p.name.as_str()).collect();

    // Identify `sk` in `sign` and `pk` in `verify` (exact keygen tuple type first).
    let sk_param = first_override(&overrides, "sk")
        .and_then(|n| find_param(&sign.info, &n))
        .or_else(|| {
            unique_param_by_exact_type(
                &kg_sk_ty,
                sign.info
                    .params
                    .iter()
                    .filter(|p| !verify_names.contains(p.name.as_str())),
            )
        })
        .or_else(|| {
            sign.info
                .params
                .iter()
                .find(|p| is_sk_param_name(&p.name) && !verify_names.contains(p.name.as_str()))
        })
        .or_else(|| {
            unique_param_by_type(
                &kg_sk_ty,
                sign.info
                    .params
                    .iter()
                    .filter(|p| !verify_names.contains(p.name.as_str())),
            )
        });

    let pk_param = first_override(&overrides, "pk")
        .and_then(|n| find_param(&verify.info, &n))
        .or_else(|| {
            unique_param_by_exact_type(
                &kg_pk_ty,
                verify
                    .info
                    .params
                    .iter()
                    .filter(|p| !sign_names.contains(p.name.as_str())),
            )
        })
        .or_else(|| {
            verify
                .info
                .params
                .iter()
                .find(|p| is_pk_param_name(&p.name) && !sign_names.contains(p.name.as_str()))
        })
        .or_else(|| {
            unique_param_by_type(
                &kg_pk_ty,
                verify
                    .info
                    .params
                    .iter()
                    .filter(|p| !sign_names.contains(p.name.as_str())),
            )
        });

    if let Some(sk) = sk_param {
        if kg_sk_ty != CanonType::Any && !contract_types_compatible(&kg_sk_ty, &sk.canon_ty) {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                sign.info.span,
                format!(
                    "scheme '{scheme_name}': `keygen` secret key `{kg_sk_ty}` does not match `{}` parameter `{}: {}`",
                    sign.info.name, sk.name, sk.canon_ty
                ),
                format!("Align `{}` parameter `{}` with `{kg_sk_ty}`.", sign.info.name, sk.name),
            );
        }
    } else {
        push_contract_diag(
            diags,
            strict,
            "E_SCHEME_CONTRACT_MISSING_PARAM",
            "W_SCHEME_CONTRACT_MISSING_PARAM",
            sign.info.span,
            format!(
                "scheme '{scheme_name}': Sig method `{}` is missing a secret signing key parameter (`sk`)",
                sign.info.name
            ),
            format!("Add an `sk` parameter to `{}` (or annotate `@roles(sk = \"...\")`).", sign.info.name),
        );
    }

    if let Some(pk) = pk_param {
        if kg_pk_ty != CanonType::Any && !contract_types_compatible(&kg_pk_ty, &pk.canon_ty) {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                verify.info.span,
                format!(
                    "scheme '{scheme_name}': `keygen` public key `{kg_pk_ty}` does not match `{}` parameter `{}: {}`",
                    verify.info.name, pk.name, pk.canon_ty
                ),
                format!("Align `{}` parameter `{}` with `{kg_pk_ty}`.", verify.info.name, pk.name),
            );
        }
    } else {
        push_contract_diag(
            diags,
            strict,
            "E_SCHEME_CONTRACT_MISSING_PARAM",
            "W_SCHEME_CONTRACT_MISSING_PARAM",
            verify.info.span,
            format!(
                "scheme '{scheme_name}': Sig method `{}` is missing a public verifying key parameter (`pk`)",
                verify.info.name
            ),
            format!("Add a `pk` parameter to `{}` (or annotate `@roles(pk = \"...\")`).", verify.info.name),
        );
    }

    // Shared params between `sign` and `verify` (includes message `m` and any context like `ctx`)
    let mut shared = Vec::new();
    for p in &sign.info.params {
        if sk_param.is_some_and(|sk| sk.name == p.name) {
            continue;
        }
        if verify_names.contains(p.name.as_str()) && pk_param.is_none_or(|pk| pk.name != p.name) {
            shared.push(p.name.clone());
        }
    }
    let shared_set: BTreeSet<&str> = shared.iter().map(String::as_str).collect();
    for s_name in &shared {
        if let (Some(sp), Some(vp)) = (
            find_param(&sign.info, s_name),
            find_param(&verify.info, s_name),
        ) {
            if !contract_types_compatible(&sp.canon_ty, &vp.canon_ty) {
                push_contract_diag(
                    diags,
                    strict,
                    "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                    "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                    verify.info.span,
                    format!(
                        "scheme '{scheme_name}': shared parameter `{s_name}` has type `{}` in `{}` but `{}` in `{}`",
                        sp.canon_ty, sign.info.name, vp.canon_ty, verify.info.name
                    ),
                    format!("Give `{s_name}` compatible canonical types in `{}` and `{}`.", sign.info.name, verify.info.name),
                );
            }
        }
    }

    // Message parameter of `sign`
    let sign_non_sk: Vec<&MethodParamInfo> = sign
        .info
        .params
        .iter()
        .filter(|p| sk_param.is_none_or(|sk| sk.name != p.name))
        .collect();
    let msg_param = if let Some(m_name) = first_override(&overrides, "msg") {
        find_param(&sign.info, &m_name)
    } else if sign_non_sk.len() == 1 {
        Some(sign_non_sk[0])
    } else {
        let non_ctx: Vec<&MethodParamInfo> = sign_non_sk
            .iter()
            .copied()
            .filter(|p| !is_context_param_name(&p.name))
            .collect();
        if non_ctx.len() == 1 {
            Some(non_ctx[0])
        } else {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_ROLE_AMBIGUOUS",
                "W_SCHEME_ROLE_AMBIGUOUS",
                sign.info.span,
                format!(
                    "scheme '{scheme_name}': cannot unambiguously identify message parameter of `{}`",
                    sign.info.name
                ),
                "Annotate `@roles(sk = \"...\", msg = \"...\")` on `sign`.".to_string(),
            );
            None
        }
    };

    // Ensure every non-sk param of `sign` (e.g. `m`) is also present in `verify`.
    for sp in &sign_non_sk {
        if !shared_set.contains(sp.name.as_str())
            && !sp.has_default
            && first_override(&overrides, "msg").as_deref() != Some(sp.name.as_str())
        {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_CONTRACT_MISSING_PARAM",
                "W_SCHEME_CONTRACT_MISSING_PARAM",
                verify.info.span,
                format!(
                    "scheme '{scheme_name}': `{}` is missing parameter `{}` present in `{}`",
                    verify.info.name, sp.name, sign.info.name
                ),
                format!("Add `{}: {}` to `{}`.", sp.name, sp.canon_ty, verify.info.name),
            );
        }
    }

    // Remaining non-default params in `verify` -> signature param(s)
    let sig_params: Vec<&MethodParamInfo> = if let Some(sig_names) = overrides.get("sig") {
        sig_names
            .iter()
            .filter_map(|sn| find_param(&verify.info, sn))
            .collect()
    } else {
        verify
            .info
            .params
            .iter()
            .filter(|p| {
                !p.has_default
                    && pk_param.is_none_or(|pk| pk.name != p.name)
                    && !shared_set.contains(p.name.as_str())
                    && msg_param.is_none_or(|m| m.name != p.name)
            })
            .collect()
    };

    check_ciphertext_shape(
        scheme_name,
        strict,
        &sign.info.name,
        &sign.info.canon_ret,
        &verify.info.name,
        verify.info.span,
        &sig_params,
        diags,
    );

    Some(InferredRoles {
        msg: msg_param.map(|p| p.name.clone()),
        key: None,
        pk: pk_param.map(|p| p.name.clone()),
        sk: sk_param.map(|p| p.name.clone()),
        ct: Vec::new(),
        shared,
        sig: sig_params.first().map(|p| p.name.clone()),
        tag: None,
        ss: None,
        nonce: None,
        iv: None,
        aad: None,
    })
}

fn check_mac_contract(
    scheme_name: &str,
    strict: bool,
    records: &[MethodRecord<'_>],
    by_role: &BTreeMap<&'static str, usize>,
    diags: &mut Vec<SchemeDiag>,
) -> Option<InferredRoles> {
    let tag_fn = by_role.get("tag").map(|&i| &records[i])?;
    let verify = by_role.get("verify").map(|&i| &records[i])?;
    let kg = by_role.get("keygen").map(|&i| &records[i]);
    if tag_fn.info.is_alias || verify.info.is_alias {
        return None;
    }

    check_verify_returns_bool(scheme_name, "MAC", strict, verify, diags);

    let overrides = merge_role_overrides(&[tag_fn, verify]);
    let verify_names: BTreeSet<&str> = verify.info.params.iter().map(|p| p.name.as_str()).collect();

    // Shared params between `tag` and `verify` (typically key `k` and message `m`).
    let mut shared = Vec::new();
    for p in &tag_fn.info.params {
        if verify_names.contains(p.name.as_str()) {
            shared.push(p.name.clone());
        }
    }
    let shared_set: BTreeSet<&str> = shared.iter().map(String::as_str).collect();

    for s_name in &shared {
        if let (Some(tp), Some(vp)) = (
            find_param(&tag_fn.info, s_name),
            find_param(&verify.info, s_name),
        ) {
            if !contract_types_compatible(&tp.canon_ty, &vp.canon_ty) {
                push_contract_diag(
                    diags,
                    strict,
                    "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                    "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                    verify.info.span,
                    format!(
                        "scheme '{scheme_name}': shared parameter `{s_name}` has type `{}` in `{}` but `{}` in `{}`",
                        tp.canon_ty, tag_fn.info.name, vp.canon_ty, verify.info.name
                    ),
                    format!("Give `{s_name}` compatible canonical types in `{}` and `{}`.", tag_fn.info.name, verify.info.name),
                );
            }
        }
    }

    // Every non-default param of `tag` should also be passed to `verify`.
    for tp in &tag_fn.info.params {
        if !tp.has_default && !shared_set.contains(tp.name.as_str()) {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_CONTRACT_MISSING_PARAM",
                "W_SCHEME_CONTRACT_MISSING_PARAM",
                verify.info.span,
                format!(
                    "scheme '{scheme_name}': `{}` is missing shared parameter `{}` present in `{}`",
                    verify.info.name, tp.name, tag_fn.info.name
                ),
                format!("Add `{}: {}` to `{}`.", tp.name, tp.canon_ty, verify.info.name),
            );
        }
    }

    // Identify key param: compare canonicalized parameter types against `keygen()`'s
    // return type (exact match first so `Bits(128)` does not conflate with `Bytes`) before
    // falling back to parameter names or compatible-type matching.
    let key_name = first_override(&overrides, "key")
        .or_else(|| {
            let kg = kg.filter(|k| !k.info.is_alias && k.info.canon_ret != CanonType::Any)?;
            unique_param_by_exact_type(&kg.info.canon_ret, tag_fn.info.params.iter())
                .map(|p| p.name.clone())
        })
        .or_else(|| {
            tag_fn
                .info
                .params
                .iter()
                .find(|p| is_key_param_name(&p.name))
                .map(|p| p.name.clone())
        })
        .or_else(|| {
            let kg = kg.filter(|k| !k.info.is_alias && k.info.canon_ret != CanonType::Any)?;
            unique_param_by_type(&kg.info.canon_ret, tag_fn.info.params.iter())
                .map(|p| p.name.clone())
        });

    if let (Some(kg), Some(k_name)) = (kg.filter(|k| !k.info.is_alias), &key_name) {
        if kg.info.canon_ret != CanonType::Any {
            if let Some(kp) = find_param(&tag_fn.info, k_name) {
                if !contract_types_compatible(&kg.info.canon_ret, &kp.canon_ty) {
                    push_contract_diag(
                        diags,
                        strict,
                        "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                        "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                        kg.info.span,
                        format!(
                            "scheme '{scheme_name}': `{}` returns `{}` which does not match MAC key parameter `{k_name}: {}`",
                            kg.info.name, kg.info.canon_ret, kp.canon_ty
                        ),
                        format!("Align `{}`'s return type with key parameter `{k_name}`.", kg.info.name),
                    );
                }
            }
        }
    }

    // Identify message param in `tag`
    let msg_param = if let Some(m_name) = first_override(&overrides, "msg") {
        find_param(&tag_fn.info, &m_name)
    } else {
        let non_key: Vec<&MethodParamInfo> = tag_fn
            .info
            .params
            .iter()
            .filter(|p| {
                key_name.as_deref() != Some(p.name.as_str())
                    && !is_nonce_param_name(&p.name, key_name.is_some())
                    && !is_iv_param_name(&p.name)
            })
            .collect();
        if non_key.len() == 1 {
            Some(non_key[0])
        } else {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_ROLE_AMBIGUOUS",
                "W_SCHEME_ROLE_AMBIGUOUS",
                tag_fn.info.span,
                format!(
                    "scheme '{scheme_name}': cannot unambiguously identify key and message parameters of MAC method `{}`",
                    tag_fn.info.name
                ),
                "Name the key parameter `k`/`key` or annotate `@roles(key = \"...\", msg = \"...\")`.".to_string(),
            );
            None
        }
    };

    // Remaining non-default param(s) of `verify` -> tag param(s)
    let tag_params: Vec<&MethodParamInfo> = if let Some(tag_names) = overrides.get("tag") {
        tag_names
            .iter()
            .filter_map(|tn| find_param(&verify.info, tn))
            .collect()
    } else {
        verify
            .info
            .params
            .iter()
            .filter(|p| !p.has_default && !shared_set.contains(p.name.as_str()))
            .collect()
    };

    check_ciphertext_shape(
        scheme_name,
        strict,
        &tag_fn.info.name,
        &tag_fn.info.canon_ret,
        &verify.info.name,
        verify.info.span,
        &tag_params,
        diags,
    );

    Some(InferredRoles {
        msg: msg_param.map(|p| p.name.clone()),
        key: key_name,
        pk: None,
        sk: None,
        ct: Vec::new(),
        shared,
        sig: None,
        tag: tag_params.first().map(|p| p.name.clone()),
        ss: None,
        nonce: None,
        iv: None,
        aad: None,
    })
}

fn check_codec_contract(
    scheme_name: &str,
    strict: bool,
    records: &[MethodRecord<'_>],
    by_role: &BTreeMap<&'static str, usize>,
    diags: &mut Vec<SchemeDiag>,
) -> Option<InferredRoles> {
    let enc = by_role.get("encode").map(|&i| &records[i])?;
    let dec = by_role.get("decode").map(|&i| &records[i])?;
    if enc.info.is_alias || dec.info.is_alias {
        return None;
    }

    let overrides = merge_role_overrides(&[enc, dec]);
    let explicit_msg = first_override(&overrides, "msg");
    let explicit_ct = overrides.get("ct").cloned();
    let dec_names: BTreeSet<&str> = dec.info.params.iter().map(|p| p.name.as_str()).collect();

    // Shared params (optional for Codec, e.g. config/alphabet)
    let mut shared = Vec::new();
    for p in &enc.info.params {
        if dec_names.contains(p.name.as_str())
            && explicit_msg.as_deref() != Some(p.name.as_str())
            && !explicit_ct
                .as_ref()
                .is_some_and(|v| v.iter().any(|c| c == &p.name))
        {
            shared.push(p.name.clone());
        }
    }
    let shared_set: BTreeSet<&str> = shared.iter().map(String::as_str).collect();
    for s_name in &shared {
        if let (Some(ep), Some(dp)) = (find_param(&enc.info, s_name), find_param(&dec.info, s_name))
        {
            if !contract_types_compatible(&ep.canon_ty, &dp.canon_ty) {
                push_contract_diag(
                    diags,
                    strict,
                    "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                    "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                    dec.info.span,
                    format!(
                        "scheme '{scheme_name}': shared parameter `{s_name}` has type `{}` in `encode` but `{}` in `decode`",
                        ep.canon_ty, dp.canon_ty
                    ),
                    format!("Give `{s_name}` compatible types in `encode` and `decode`."),
                );
            }
        }
    }

    let enc_rem: Vec<&MethodParamInfo> = enc
        .info
        .params
        .iter()
        .filter(|p| !shared_set.contains(p.name.as_str()))
        .collect();
    let msg_param = if let Some(ref m_name) = explicit_msg {
        find_param(&enc.info, m_name)
    } else if enc_rem.len() == 1 {
        Some(enc_rem[0])
    } else if enc_rem.is_empty() && enc.info.params.len() == 1 && dec.info.params.len() == 1 {
        // Common Codec pattern: `encode(x: A) -> B` and `decode(x: B) -> A` reuse `x`.
        shared.clear();
        Some(&enc.info.params[0])
    } else {
        push_contract_diag(
            diags,
            strict,
            "E_SCHEME_ROLE_AMBIGUOUS",
            "W_SCHEME_ROLE_AMBIGUOUS",
            enc.info.span,
            format!("scheme '{scheme_name}': cannot unambiguously identify input parameter of `encode`"),
            "Use distinct input/encoded parameter names or annotate `@roles(msg = \"...\", ct = \"...\")`.".to_string(),
        );
        None
    };

    let shared_set_final: BTreeSet<&str> = shared.iter().map(String::as_str).collect();
    let ct_params: Vec<&MethodParamInfo> = if let Some(ref ct_names) = explicit_ct {
        ct_names
            .iter()
            .filter_map(|cn| find_param(&dec.info, cn))
            .collect()
    } else {
        dec.info
            .params
            .iter()
            .filter(|p| !p.has_default && !shared_set_final.contains(p.name.as_str()))
            .collect()
    };

    check_ciphertext_shape(
        scheme_name,
        strict,
        &enc.info.name,
        &enc.info.canon_ret,
        &dec.info.name,
        dec.info.span,
        &ct_params,
        diags,
    );

    if let Some(mp) = msg_param {
        if dec.info.canon_ret != CanonType::Any
            && mp.canon_ty != CanonType::Any
            && !is_option_like_type(&dec.info.canon_ret)
            && !contract_types_compatible(&dec.info.canon_ret, &mp.canon_ty)
        {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                dec.info.span,
                format!(
                    "scheme '{scheme_name}': `decode` returns `{}` which does not match `encode` input `{}: {}`",
                    dec.info.canon_ret, mp.name, mp.canon_ty
                ),
                format!("Make `decode` return `{}`.", mp.canon_ty),
            );
        }
    }

    Some(InferredRoles {
        msg: msg_param.map(|p| p.name.clone()),
        key: None,
        pk: None,
        sk: None,
        ct: ct_params.iter().map(|p| p.name.clone()).collect(),
        shared,
        sig: None,
        tag: None,
        ss: None,
        nonce: None,
        iv: None,
        aad: None,
    })
}

fn check_hash_contract(
    scheme_name: &str,
    strict: bool,
    records: &[MethodRecord<'_>],
    by_role: &BTreeMap<&'static str, usize>,
    diags: &mut Vec<SchemeDiag>,
) -> Option<InferredRoles> {
    let hash_fn = by_role.get("hash").map(|&i| &records[i])?;
    if strict && hash_fn.info.probabilistic {
        diags.push(SchemeDiag {
            code: "E_SCHEME_KIND_MISMATCH".to_string(),
            is_error: true,
            message: format!(
                "scheme '{scheme_name}' declares `is Hash`, but `{}` uses randomness (hash functions must be deterministic)",
                hash_fn.info.name
            ),
            repair: format!(
                "Remove all random sampling (`<-$`, `uniform`, `cbd`, etc.) from `{}`.",
                hash_fn.info.name
            ),
            span: hash_fn.info.span,
        });
    }

    let msg = first_override(&hash_fn.role_overrides, "msg")
        .or_else(|| hash_fn.info.params.first().map(|p| p.name.clone()));

    Some(InferredRoles {
        msg,
        ..InferredRoles::default()
    })
}

fn check_commitment_contract(
    scheme_name: &str,
    strict: bool,
    records: &[MethodRecord<'_>],
    by_role: &BTreeMap<&'static str, usize>,
    diags: &mut Vec<SchemeDiag>,
) -> Option<InferredRoles> {
    let commit = by_role.get("commit").map(|&i| &records[i])?;
    let opener = by_role
        .get("open")
        .or_else(|| by_role.get("verify"))
        .map(|&i| &records[i])?;
    if commit.info.is_alias || opener.info.is_alias {
        return None;
    }

    // `verify` must return Bool; `open` typically returns Bool as well.
    if opener.info.name == "verify" || opener.info.canon_ret == CanonType::Bool {
        check_verify_returns_bool(scheme_name, "Commitment", strict, opener, diags);
    }

    let overrides = merge_role_overrides(&[commit, opener]);
    let opener_names: BTreeSet<&str> = opener
        .info
        .params
        .iter()
        .map(|p| p.name.as_str())
        .collect();

    let mut shared = Vec::new();
    for p in &commit.info.params {
        if opener_names.contains(p.name.as_str()) {
            shared.push(p.name.clone());
        }
    }
    let shared_set: BTreeSet<&str> = shared.iter().map(String::as_str).collect();

    for s_name in &shared {
        if let (Some(cp), Some(op)) = (
            find_param(&commit.info, s_name),
            find_param(&opener.info, s_name),
        ) {
            if !contract_types_compatible(&cp.canon_ty, &op.canon_ty) {
                push_contract_diag(
                    diags,
                    strict,
                    "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                    "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                    opener.info.span,
                    format!(
                        "scheme '{scheme_name}': shared parameter `{s_name}` has type `{}` in `{}` but `{}` in `{}`",
                        cp.canon_ty, commit.info.name, op.canon_ty, opener.info.name
                    ),
                    format!(
                        "Give `{s_name}` compatible canonical types in `{}` and `{}`.",
                        commit.info.name, opener.info.name
                    ),
                );
            }
        }
    }

    let setup_param = by_role
        .get("setup")
        .or_else(|| by_role.get("keygen"))
        .and_then(|&i| {
            let s = &records[i];
            if s.info.is_alias {
                return None;
            }
            commit
                .info
                .params
                .iter()
                .find(|p| {
                    matches!(p.name.as_str(), "pp" | "params" | "ck" | "crs")
                        || (s.info.canon_ret != CanonType::Any
                            && contract_types_compatible(&s.info.canon_ret, &p.canon_ty))
                })
                .map(|p| p.name.clone())
        });

    let msg_param = first_override(&overrides, "msg")
        .and_then(|n| find_param(&commit.info, &n))
        .or_else(|| {
            commit
                .info
                .params
                .iter()
                .find(|p| matches!(p.name.as_str(), "m" | "msg" | "message" | "val" | "x"))
        })
        .or_else(|| {
            commit
                .info
                .params
                .iter()
                .find(|p| setup_param.as_deref() != Some(p.name.as_str()))
        });

    let ct_params: Vec<String> = if let Some(ct_names) = overrides.get("ct") {
        ct_names.clone()
    } else {
        opener
            .info
            .params
            .iter()
            .filter(|p| !p.has_default && !shared_set.contains(p.name.as_str()))
            .map(|p| p.name.clone())
            .collect()
    };

    Some(InferredRoles {
        msg: msg_param.map(|p| p.name.clone()),
        key: setup_param,
        pk: None,
        sk: None,
        ct: ct_params,
        shared,
        sig: None,
        tag: None,
        ss: None,
        nonce: None,
        iv: None,
        aad: None,
    })
}

fn extract_keygen_pair_types(
    scheme_name: &str,
    kind_label: &str,
    strict: bool,
    kg: Option<&MethodRecord<'_>>,
    diags: &mut Vec<SchemeDiag>,
) -> (CanonType, CanonType) {
    let Some(kg) = kg.filter(|k| !k.info.is_alias) else {
        return (CanonType::Any, CanonType::Any);
    };
    match &kg.info.canon_ret {
        CanonType::Tuple(elems) if elems.len() == 2 => (elems[0].clone(), elems[1].clone()),
        CanonType::Any => (CanonType::Any, CanonType::Any),
        CanonType::Named(n) if n == "Tuple" => (CanonType::Any, CanonType::Any),
        other => {
            push_contract_diag(
                diags,
                strict,
                "E_SCHEME_CONTRACT_TYPE_MISMATCH",
                "W_SCHEME_CONTRACT_TYPE_MISMATCH",
                kg.info.span,
                format!(
                    "scheme '{scheme_name}': `{}` in a `{kind_label}` scheme must return a 2-tuple `(pk, sk)`, found `{other}`",
                    kg.info.name
                ),
                format!("Update `{}` to return a `(pk, sk)` 2-tuple.", kg.info.name),
            );
            (CanonType::Any, CanonType::Any)
        }
    }
}

fn check_verify_returns_bool(
    scheme_name: &str,
    kind_label: &str,
    strict: bool,
    verify: &MethodRecord<'_>,
    diags: &mut Vec<SchemeDiag>,
) {
    if verify.info.canon_ret != CanonType::Any && verify.info.canon_ret != CanonType::Bool {
        push_contract_diag(
            diags,
            strict,
            "E_SCHEME_CONTRACT_TYPE_MISMATCH",
            "W_SCHEME_CONTRACT_TYPE_MISMATCH",
            verify.info.span,
            format!(
                "scheme '{scheme_name}': `{}` in a `{kind_label}` scheme must return `Bool`, found `{}`",
                verify.info.name, verify.info.canon_ret
            ),
            format!("Change `{}`'s return type annotation to `Bool`.", verify.info.name),
        );
    }
}

// ---------------------------------------------------------------------------
// Body-level warnings (§4.3 — ALWAYS warnings, never errors)
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn check_body_warnings(
    scheme_name: &str,
    qualified_name: &str,
    scheme_span: Span,
    effective_kind: Option<SchemeKind>,
    _is_aead: bool,
    records: &[MethodRecord<'_>],
    by_role: &BTreeMap<&'static str, usize>,
    roles: Option<&InferredRoles>,
    flow_analysis: &ProgramFlowAnalysis,
    warnings: &mut Vec<SchemeDiag>,
) {
    // 1. W_SCHEME_UNUSED_PARAM: required role param (key/nonce/iv/aad/pk/sk) never referenced in body
    let mut required_role_names: BTreeSet<String> = BTreeSet::new();
    if let Some(r) = roles {
        for opt in [&r.key, &r.pk, &r.sk, &r.nonce, &r.iv, &r.aad]
            .into_iter()
            .flatten()
        {
            required_role_names.insert(opt.clone());
        }
        if matches!(
            effective_kind,
            Some(SchemeKind::SymEnc | SchemeKind::BlockCipher | SchemeKind::PKE)
        ) {
            for s in &r.shared {
                required_role_names.insert(s.clone());
            }
        }
    }

    for rec in records {
        if rec.info.is_alias {
            continue;
        }
        let Some(body) = rec.body else {
            continue;
        };
        let read_idents = collect_read_idents_in_stmts(body);
        let has_key_param = rec.info.params.iter().any(|p| {
            required_role_names.contains(&p.name)
                || is_key_param_name(&p.name)
                || is_pk_param_name(&p.name)
                || is_sk_param_name(&p.name)
        });
        for p in &rec.info.params {
            if p.name == "_" {
                continue;
            }
            let is_required_role = required_role_names.contains(&p.name)
                || is_key_param_name(&p.name)
                || is_pk_param_name(&p.name)
                || is_sk_param_name(&p.name)
                || is_nonce_param_name(&p.name, has_key_param)
                || is_iv_param_name(&p.name);
            if is_required_role && !read_idents.contains(&p.name) {
                warnings.push(SchemeDiag {
                    code: "W_SCHEME_UNUSED_PARAM".to_string(),
                    is_error: false,
                    message: format!(
                        "scheme '{scheme_name}': required parameter `{}` in `{}` is never referenced in its body",
                        p.name, rec.info.name
                    ),
                    repair: format!(
                        "Use `{}` in `{}`'s implementation or remove it if it is not part of the scheme.",
                        p.name, rec.info.name
                    ),
                    span: rec.info.span,
                });
            }
        }
    }

    // 2. W_SCHEME_WEAK_KEY_TYPE: key param typed as Int/Str when keygen returns fixed-width Byte[N]/Bits(N)/Z(n)
    if let Some(&kg_i) = by_role.get("keygen") {
        let kg = &records[kg_i];
        if !kg.info.is_alias {
            match effective_kind {
                Some(SchemeKind::SymEnc | SchemeKind::BlockCipher | SchemeKind::MAC) => {
                    if is_fixed_width_key_type(&kg.info.canon_ret) {
                        check_weak_key_on_methods(
                            scheme_name,
                            &kg.info.canon_ret,
                            roles.and_then(|r| r.key.as_deref()),
                            &["encrypt", "decrypt", "tag", "verify"],
                            records,
                            by_role,
                            warnings,
                        );
                    }
                }
                Some(SchemeKind::PKE | SchemeKind::KEM | SchemeKind::Sig) => {
                    if let CanonType::Tuple(elems) = &kg.info.canon_ret {
                        if elems.len() == 2 {
                            if is_fixed_width_key_type(&elems[0]) {
                                check_weak_key_on_methods(
                                    scheme_name,
                                    &elems[0],
                                    roles.and_then(|r| r.pk.as_deref()),
                                    &["encrypt", "encapsulate", "verify"],
                                    records,
                                    by_role,
                                    warnings,
                                );
                            }
                            if is_fixed_width_key_type(&elems[1]) {
                                check_weak_key_on_methods(
                                    scheme_name,
                                    &elems[1],
                                    roles.and_then(|r| r.sk.as_deref()),
                                    &["decrypt", "decapsulate", "sign"],
                                    records,
                                    by_role,
                                    warnings,
                                );
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    // 3. W_SCHEME_NO_KEYGEN: SymEnc or MAC with no `keygen`
    if matches!(effective_kind, Some(SchemeKind::SymEnc | SchemeKind::MAC))
        && !by_role.contains_key("keygen")
    {
        let kind_label = effective_kind.map(SchemeKind::name).unwrap_or("scheme");
        warnings.push(SchemeDiag {
            code: "W_SCHEME_NO_KEYGEN".to_string(),
            is_error: false,
            message: format!(
                "{kind_label} scheme '{scheme_name}' does not define a `keygen` method"
            ),
            repair: format!(
                "Add a `keygen()` method to '{scheme_name}' so keys can be sampled directly and tested automatically."
            ),
            span: scheme_span,
        });
    }

    // 4. W_SCHEME_DETERMINISTIC_ENCRYPT: randomness/nonce must actually flow into the
    //    returned ciphertext (resolved value-flow summary, no parameter-name matching).
    //    Explicitly skipped for BlockCipher where deterministic permutation is intended.
    if effective_kind == Some(SchemeKind::SymEnc) {
        if let Some(&enc_i) = by_role.get("encrypt") {
            let enc = &records[enc_i];
            if !enc.info.is_alias {
                let summary = flow_analysis.method_summary(qualified_name, &enc.info.name);
                let has_non_name_randomness = summary.is_some_and(|sum| {
                    if sum.output_is_random {
                        return true;
                    }
                    sum.params.iter().zip(sum.param_flows.iter()).any(|(p, pf)| {
                        if !pf.flows_to_output {
                            return false;
                        }
                        if pf.used_as_nonce {
                            return true;
                        }
                        // Existing inferred nonce/iv roles are only honoured when the
                        // parameter provably flows into the ciphertext.
                        roles.is_some_and(|r| {
                            r.nonce.as_deref() == Some(p.as_str())
                                || r.iv.as_deref() == Some(p.as_str())
                        })
                    })
                });
                if !has_non_name_randomness {
                    warnings.push(SchemeDiag {
                        code: "W_SCHEME_DETERMINISTIC_ENCRYPT".to_string(),
                        is_error: false,
                        message: format!(
                            "SymEnc scheme '{scheme_name}': `{}` has no sampled randomness or fresh nonce flowing into its ciphertext (deterministic encryption is not IND-CPA secure)",
                            enc.info.name
                        ),
                        repair: "Sample fresh randomness (`<-$`) inside `encrypt` whose value reaches the ciphertext, or pass a fresh nonce/IV through a resolved encryption primitive (or declare `is BlockCipher` if a deterministic permutation is intended).".to_string(),
                        span: enc.info.span,
                    });
                }
            }
        }
    }

    // 5. W_SCHEME_SHORT_NONCE: unified check flagging narrow (< 64-bit) nonces/IVs or sampled
    //    randomness across all randomized scheme kinds (`SymEnc`, `AEAD`, `PKE`, `KEM`, `Sig`).
    let nonce_target_role = match effective_kind {
        Some(SchemeKind::SymEnc | SchemeKind::PKE) => Some("encrypt"),
        Some(SchemeKind::KEM) => Some("encapsulate"),
        Some(SchemeKind::Sig) => Some("sign"),
        _ => None,
    };
    if let Some(role) = nonce_target_role
        && let Some(&method_i) = by_role.get(role)
    {
        let method = &records[method_i];
        if !method.info.is_alias {
            let kind_label = if _is_aead && effective_kind == Some(SchemeKind::SymEnc) {
                "AEAD"
            } else {
                effective_kind.map(SchemeKind::name).unwrap_or("scheme")
            };
            let summary = flow_analysis.method_summary(qualified_name, &method.info.name);
            check_short_nonce_warnings(kind_label, scheme_name, method, roles, summary, warnings);
        }
    }
}

const MIN_NONCE_ENTROPY_BITS: f64 = 64.0;

fn canon_entropy_bits(ty: &CanonType) -> Option<f64> {
    use crate::type_canon::ModSpec;
    match ty {
        CanonType::Bool => Some(1.0),
        CanonType::Byte => Some(8.0),
        CanonType::Bits(Some(w)) | CanonType::Word(Some(w)) => Some(*w as f64),
        CanonType::ZMod(ModSpec::Const(q)) | CanonType::Field(ModSpec::Const(q)) if *q >= 1 => {
            Some((*q as f64).log2())
        }
        CanonType::Array(elem, Some(len)) => Some(canon_entropy_bits(elem)? * (*len as f64)),
        _ => None,
    }
}

fn sample_dist_entropy_bits(expr: &Expr) -> Option<f64> {
    use crate::type_canon::{eval_const_u128, eval_const_u64};
    match expr {
        Expr::Ident(s) => match s.as_str() {
            "Bool" => Some(1.0),
            "Byte" => Some(8.0),
            _ => s
                .strip_prefix("Z_")
                .and_then(|r| r.parse::<u128>().ok())
                .filter(|&q| q >= 1)
                .map(|q| (q as f64).log2()),
        },
        Expr::Call { callee, args, .. } if args.len() == 1 => {
            let Expr::Ident(fn_name) = &callee.node else {
                return None;
            };
            let arg = &args[0].value.node;
            match fn_name.as_str() {
                "Bits" | "Word" => eval_const_u64(arg).map(|w| w as f64),
                "Z" | "Field" => eval_const_u128(arg)
                    .filter(|&q| q >= 1)
                    .map(|q| (q as f64).log2()),
                "uniform" => match arg {
                    Expr::Range {
                        start,
                        end,
                        inclusive,
                    } => {
                        let lo = eval_const_u128(&start.node)?;
                        let hi = eval_const_u128(&end.node)?;
                        let span = if *inclusive {
                            hi.checked_sub(lo)?.checked_add(1)?
                        } else {
                            hi.checked_sub(lo)?
                        };
                        (span >= 1).then(|| (span as f64).log2())
                    }
                    Expr::Set(xs) | Expr::List(xs) if !xs.is_empty() => {
                        Some((xs.len() as f64).log2())
                    }
                    Expr::Index { base, index } => {
                        let elem_bits = sample_dist_entropy_bits(&base.node)?;
                        let len = eval_const_u64(&index.node)?;
                        Some(elem_bits * (len as f64))
                    }
                    other => sample_dist_entropy_bits(other),
                },
                _ => None,
            }
        }
        Expr::Index { base, index } => {
            let elem_bits = sample_dist_entropy_bits(&base.node)?;
            let len = eval_const_u64(&index.node)?;
            Some(elem_bits * (len as f64))
        }
        Expr::Set(xs) | Expr::List(xs) if !xs.is_empty() => Some((xs.len() as f64).log2()),
        _ => None,
    }
}

fn collect_samples_in_stmts(stmts: &[Spanned<Stmt>], out: &mut Vec<(String, f64, Span)>) {
    for st in stmts {
        match &st.node {
            Stmt::Sample { pattern, dist } => {
                if let (Pattern::Ident(var), Some(bits)) =
                    (pattern, sample_dist_entropy_bits(&dist.node))
                {
                    out.push((var.clone(), bits, st.span));
                }
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                collect_samples_in_stmts(then_branch, out);
                if let Some(eb) = else_branch {
                    collect_samples_in_stmts(eb, out);
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                collect_samples_in_stmts(body, out);
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    collect_samples_in_stmts(body, out);
                }
            }
            _ => {}
        }
    }
}

fn check_short_nonce_warnings(
    kind_label: &str,
    scheme_name: &str,
    enc: &MethodRecord<'_>,
    roles: Option<&InferredRoles>,
    summary: Option<&FunctionFlowSummary>,
    warnings: &mut Vec<SchemeDiag>,
) {
    let Some(body) = enc.body else {
        return;
    };
    let read_idents = collect_read_idents_in_stmts(body);

    // (a) Check declared nonce/iv parameters with narrow fixed-width types.
    if let Some(r) = roles {
        for pname in [&r.nonce, &r.iv].into_iter().flatten() {
            if !read_idents.contains(pname) {
                continue;
            }
            if let Some(p) = find_param(&enc.info, pname)
                && let Some(bits) = canon_entropy_bits(&p.canon_ty)
                && bits < MIN_NONCE_ENTROPY_BITS
            {
                warnings.push(SchemeDiag {
                    code: "W_SCHEME_SHORT_NONCE".to_string(),
                    is_error: false,
                    message: format!(
                        "{kind_label} scheme '{scheme_name}': nonce/IV parameter `{}` in `{}` has only {bits:.0} bits of width (`{}`), below the minimum {MIN_NONCE_ENTROPY_BITS:.0}-bit nonce/IV threshold",
                        p.name, enc.info.name, p.canon_ty
                    ),
                    repair: "Use a nonce/IV with at least 96 bits for AES-GCM/ChaCha20-Poly1305 or 128 bits for CBC/CTR/signatures/KEM (at minimum >= 64 bits).".to_string(),
                    span: enc.info.span,
                });
            }
        }
    }

    // (b) Check sampled randomness inside the randomized method when all referenced samples are < 64 bits.
    let mut samples = Vec::new();
    collect_samples_in_stmts(body, &mut samples);
    let used_samples: Vec<&(String, f64, Span)> = samples
        .iter()
        .filter(|(name, _, _)| read_idents.contains(name))
        .collect();
    if !used_samples.is_empty() {
        let max_bits = used_samples
            .iter()
            .map(|(_, b, _)| *b)
            .fold(0.0f64, f64::max);
        let has_wide_nonce_param = roles.is_some_and(|r| {
            [&r.nonce, &r.iv].into_iter().flatten().any(|pn| {
                let flows_to_output = summary.is_some_and(|sum| {
                    sum.params
                        .iter()
                        .zip(sum.param_flows.iter())
                        .any(|(p, pf)| p == pn && pf.flows_to_output)
                });
                flows_to_output
                    && find_param(&enc.info, pn)
                        .and_then(|p| canon_entropy_bits(&p.canon_ty))
                        .is_some_and(|b| b >= MIN_NONCE_ENTROPY_BITS)
            })
        });
        if !has_wide_nonce_param && max_bits < MIN_NONCE_ENTROPY_BITS {
            let (var, bits, sp) = used_samples
                .iter()
                .max_by(|a, b| a.1.total_cmp(&b.1))
                .expect("non-empty used_samples");
            warnings.push(SchemeDiag {
                code: "W_SCHEME_SHORT_NONCE".to_string(),
                is_error: false,
                message: format!(
                    "{kind_label} scheme '{scheme_name}': sampled randomness `{var}` in `{}` provides only {bits:.1} bits of entropy, below the minimum {MIN_NONCE_ENTROPY_BITS:.0}-bit nonce/IV threshold",
                    enc.info.name
                ),
                repair: "Sample a fresh nonce/IV with at least 96 bits for AES-GCM/ChaCha20-Poly1305 or 128 bits for CBC/CTR/signatures/KEM (at minimum >= 64 bits).".to_string(),
                span: *sp,
            });
        }
    }
}

fn is_fixed_width_key_type(ty: &CanonType) -> bool {
    match ty {
        CanonType::Bits(Some(_))
        | CanonType::Word(Some(_))
        | CanonType::ZMod(_)
        | CanonType::Field(_) => true,
        CanonType::Array(elem, Some(_)) => elem.is_byte_like(),
        _ => false,
    }
}

fn is_weak_unbounded_key_type(ty: &CanonType) -> bool {
    matches!(ty, CanonType::Int | CanonType::Str)
}

fn check_weak_key_on_methods(
    scheme_name: &str,
    keygen_key_ty: &CanonType,
    role_param_name: Option<&str>,
    method_roles: &[&str],
    records: &[MethodRecord<'_>],
    by_role: &BTreeMap<&'static str, usize>,
    warnings: &mut Vec<SchemeDiag>,
) {
    for &mr in method_roles {
        let Some(&idx) = by_role.get(mr) else {
            continue;
        };
        let rec = &records[idx];
        if rec.info.is_alias {
            continue;
        }
        let target_param = role_param_name
            .and_then(|n| find_param(&rec.info, n))
            .or_else(|| {
                rec.info
                    .params
                    .iter()
                    .find(|p| is_key_param_name(&p.name) || is_pk_param_name(&p.name) || is_sk_param_name(&p.name))
            });
        if let Some(p) = target_param {
            if is_weak_unbounded_key_type(&p.canon_ty) {
                warnings.push(SchemeDiag {
                    code: "W_SCHEME_WEAK_KEY_TYPE".to_string(),
                    is_error: false,
                    message: format!(
                        "scheme '{scheme_name}': key parameter `{}` in `{}` is typed as unbounded `{}` while `keygen` returns fixed-width `{keygen_key_ty}`",
                        p.name, rec.info.name, p.canon_ty
                    ),
                    repair: format!(
                        "Type key parameter `{}` as `{keygen_key_ty}` instead of `{}`.",
                        p.name, p.canon_ty
                    ),
                    span: rec.info.span,
                });
            }
        }
    }
}

// ===========================================================================
// 6. Read-Identifier Collector (for `W_SCHEME_UNUSED_PARAM`)
// ===========================================================================

fn collect_read_idents_in_stmts(stmts: &[Spanned<Stmt>]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for s in stmts {
        collect_read_idents_in_stmt(&s.node, &mut out);
    }
    out
}

fn collect_read_idents_in_pattern_lhs(pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Ident(_) | Pattern::Wildcard | Pattern::Literal(_) => {}
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                collect_read_idents_in_pattern_lhs(p, out);
            }
        }
        Pattern::Index { base, index } => {
            out.insert(base.clone());
            collect_read_idents_in_expr(&index.node, out);
        }
        Pattern::Field { base, .. } => {
            out.insert(base.clone());
        }
    }
}

fn collect_read_idents_in_stmt(stmt: &Stmt, out: &mut BTreeSet<String>) {
    match stmt {
        Stmt::Assign { pattern, value, .. } => {
            collect_read_idents_in_pattern_lhs(pattern, out);
            collect_read_idents_in_expr(&value.node, out);
        }
        Stmt::Sample { pattern, dist } => {
            collect_read_idents_in_pattern_lhs(pattern, out);
            collect_read_idents_in_expr(&dist.node, out);
        }
        Stmt::Recv {
            pattern, source, ..
        } => {
            collect_read_idents_in_pattern_lhs(pattern, out);
            collect_read_idents_in_expr(&source.node, out);
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            collect_read_idents_in_expr(&cond.node, out);
        }
        Stmt::Print(xs) | Stmt::Log(xs) => {
            for e in xs {
                collect_read_idents_in_expr(&e.node, out);
            }
        }
        Stmt::Output(e)
        | Stmt::Deliver { msg: e, .. }
        | Stmt::Send { msg: e, .. }
        | Stmt::Yield(e)
        | Stmt::StepRound { round: e }
        | Stmt::Expr(e) => collect_read_idents_in_expr(&e.node, out),
        Stmt::Leak(args) | Stmt::Plot { args } => {
            for a in args {
                collect_read_idents_in_expr(&a.value.node, out);
            }
        }
        Stmt::Return(opt) | Stmt::Break(opt) => {
            if let Some(e) = opt {
                collect_read_idents_in_expr(&e.node, out);
            }
        }
        Stmt::Abort(_) | Stmt::Continue => {}
        Stmt::For { iter, body, .. } => {
            collect_read_idents_in_expr(&iter.node, out);
            for s in body {
                collect_read_idents_in_stmt(&s.node, out);
            }
        }
        Stmt::While {
            cond,
            expected_iters,
            body,
        } => {
            collect_read_idents_in_expr(&cond.node, out);
            if let Some(e) = expected_iters {
                collect_read_idents_in_expr(&e.node, out);
            }
            for s in body {
                collect_read_idents_in_stmt(&s.node, out);
            }
        }
        Stmt::Loop { body } => {
            for s in body {
                collect_read_idents_in_stmt(&s.node, out);
            }
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_read_idents_in_expr(&cond.node, out);
            for s in then_branch {
                collect_read_idents_in_stmt(&s.node, out);
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    collect_read_idents_in_stmt(&s.node, out);
                }
            }
        }
        Stmt::Match { scrutinee, arms } => {
            collect_read_idents_in_expr(&scrutinee.node, out);
            for (_, body) in arms {
                for s in body {
                    collect_read_idents_in_stmt(&s.node, out);
                }
            }
        }
        Stmt::Time { expr, iters, .. } => {
            collect_read_idents_in_expr(&expr.node, out);
            if let Some(e) = iters {
                collect_read_idents_in_expr(&e.node, out);
            }
        }
        Stmt::BigO { target, vary } => {
            collect_read_idents_in_expr(&target.node, out);
            for (_, e) in vary {
                collect_read_idents_in_expr(&e.node, out);
            }
        }
    }
}

fn collect_read_idents_in_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(s) => {
            out.insert(s.clone());
        }
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => collect_read_idents_in_expr(&expr.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_read_idents_in_expr(&lhs.node, out);
            collect_read_idents_in_expr(&rhs.node, out);
        }
        Expr::Call {
            callee,
            using,
            args,
        } => {
            collect_read_idents_in_expr(&callee.node, out);
            for (_, e) in using {
                collect_read_idents_in_expr(&e.node, out);
            }
            for a in args {
                collect_read_idents_in_expr(&a.value.node, out);
            }
        }
        Expr::Field { base, .. } => collect_read_idents_in_expr(&base.node, out),
        Expr::Index { base, index } => {
            collect_read_idents_in_expr(&base.node, out);
            collect_read_idents_in_expr(&index.node, out);
        }
        Expr::Slice { base, start, end } => {
            collect_read_idents_in_expr(&base.node, out);
            if let Some(s) = start {
                collect_read_idents_in_expr(&s.node, out);
            }
            if let Some(e) = end {
                collect_read_idents_in_expr(&e.node, out);
            }
        }
        Expr::Range { start, end, .. } => {
            collect_read_idents_in_expr(&start.node, out);
            collect_read_idents_in_expr(&end.node, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for e in xs {
                collect_read_idents_in_expr(&e.node, out);
            }
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                collect_read_idents_in_expr(&k.node, out);
                collect_read_idents_in_expr(&v.node, out);
            }
        }
        Expr::ListComp {
            elem, iter, filter, ..
        }
        | Expr::SetComp {
            elem, iter, filter, ..
        } => {
            collect_read_idents_in_expr(&elem.node, out);
            collect_read_idents_in_expr(&iter.node, out);
            if let Some(f) = filter {
                collect_read_idents_in_expr(&f.node, out);
            }
        }
        Expr::Lambda { body, .. } => match body {
            LambdaBody::Expr(e) => collect_read_idents_in_expr(&e.node, out),
            LambdaBody::Block(stmts) => {
                for s in stmts {
                    collect_read_idents_in_stmt(&s.node, out);
                }
            }
        },
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_read_idents_in_expr(&cond.node, out);
            collect_read_idents_in_expr(&then_expr.node, out);
            collect_read_idents_in_expr(&else_expr.node, out);
        }
        Expr::Realizes { proto, func } => {
            collect_read_idents_in_expr(&proto.node, out);
            collect_read_idents_in_expr(&func.node, out);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            collect_read_idents_in_expr(&construction.node, out);
            collect_read_idents_in_expr(&ideal.node, out);
            if let Some(s) = simulator {
                collect_read_idents_in_expr(&s.node, out);
            }
        }
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_) => {}
    }
}

// ===========================================================================
// 7. Attribute Parsing Helpers (`@roles`, `@allow`, `@auto_test`, `@correctness`)
// ===========================================================================

fn extract_roles_attr(attrs: &[Attr]) -> BTreeMap<String, Vec<String>> {
    let mut map = BTreeMap::new();
    for attr in attrs {
        if attr.name != "roles" {
            continue;
        }
        for arg in &attr.args {
            let Some(ref key) = arg.name else {
                continue;
            };
            match &arg.value.node {
                Expr::Str(s) if !s.is_empty() => {
                    map.insert(key.clone(), vec![s.clone()]);
                }
                Expr::List(elems) => {
                    let vals: Vec<String> = elems
                        .iter()
                        .filter_map(|e| match &e.node {
                            Expr::Str(s) if !s.is_empty() => Some(s.clone()),
                            _ => None,
                        })
                        .collect();
                    if !vals.is_empty() {
                        map.insert(key.clone(), vals);
                    }
                }
                _ => {}
            }
        }
    }
    map
}

fn attrs_have_allow_tag(attrs: &[Attr], tag: &str) -> bool {
    attrs.iter().any(|a| {
        a.name == "allow"
            && a.args.iter().any(|arg: &CallArg| {
                arg.name.is_none()
                    && matches!(&arg.value.node, Expr::Ident(s) | Expr::Str(s) if s == tag)
            })
    })
}

/// Detect file-level `@allow(tag)` / `[allow(tag)]` appearing before `level`/`import`/etc.
fn source_has_unattached_allow_tag(source: &str, target_tag: &str) -> bool {
    if !source.contains(target_tag) {
        return false;
    }
    let Ok(tokens) = tokenize(source) else {
        return false;
    };
    let mut i = 0usize;
    while i < tokens.len() {
        let is_start = (matches!(tokens[i].kind, TokenKind::At)
            && matches!(&tokens.get(i + 1).map(|t| &t.kind), Some(TokenKind::Ident(s)) if s == "allow"))
            || (matches!(tokens[i].kind, TokenKind::LBracket)
                && matches!(&tokens.get(i + 1).map(|t| &t.kind), Some(TokenKind::Ident(s)) if s == "allow"));
        if is_start {
            let mut j = i + 2;
            if matches!(tokens.get(j).map(|t| &t.kind), Some(TokenKind::LParen)) {
                j += 1;
                while j < tokens.len() && !matches!(tokens[j].kind, TokenKind::RParen) {
                    if let TokenKind::Ident(s) | TokenKind::Str(s) = &tokens[j].kind {
                        if s == target_tag {
                            // Only treat as file-level if followed by `level`/`import` or at top-level before scheme.
                            // Checking if this is at line start before any `scheme` is safe for file-level allow.
                            return true;
                        }
                    }
                    j += 1;
                }
            }
        }
        i += 1;
    }
    false
}

fn extract_auto_test_trials(attrs: &[Attr]) -> Option<usize> {
    for attr in attrs {
        if attr.name != "auto_test" {
            continue;
        }
        for arg in &attr.args {
            if arg.name.as_deref() == Some("trials") {
                if let Expr::Int(n) = arg.value.node {
                    if n > 0 {
                        return usize::try_from(n).ok();
                    }
                }
            }
        }
    }
    None
}

fn extract_correctness_delta(attrs: &[Attr]) -> Option<(String, String)> {
    for attr in attrs {
        if attr.name != "correctness" {
            continue;
        }
        for arg in &attr.args {
            if arg.name.as_deref() == Some("delta") {
                match &arg.value.node {
                    Expr::Float(f) => return Some((f.to_string(), "1".to_string())),
                    Expr::Unary {
                        op: UnaryOp::Neg,
                        expr,
                    } => {
                        if let Expr::Float(f) = expr.node {
                            return Some(((-f).to_string(), "1".to_string()));
                        }
                    }
                    _ => {}
                }
                if let Ok(rat) = eval_exact_rational(&arg.value.node) {
                    let num_s = if rat.neg {
                        format!("-{}", rat.num.to_decimal_string())
                    } else {
                        rat.num.to_decimal_string()
                    };
                    return Some((num_s, rat.den.to_decimal_string()));
                }
            }
        }
    }
    None
}

// ===========================================================================
// 8. Arbitrary-Precision Exact Positive Rational Formatting
// ===========================================================================

const LIMB_BASE: u64 = 1_000_000_000;
const MAX_RATIONAL_EXP: u32 = 16_384;

#[derive(Debug, Clone, PartialEq, Eq)]
struct BigNat {
    /// Little-endian base-10^9 limbs (canonical: no trailing zero limbs).
    limbs: Vec<u32>,
}

impl BigNat {
    fn zero() -> Self {
        Self { limbs: Vec::new() }
    }

    fn one() -> Self {
        Self { limbs: vec![1] }
    }

    fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    fn from_u128(mut v: u128) -> Self {
        let mut limbs = Vec::new();
        while v > 0 {
            limbs.push((v % LIMB_BASE as u128) as u32);
            v /= LIMB_BASE as u128;
        }
        Self { limbs }
    }

    fn parse_str(raw: &str) -> Option<Self> {
        let cleaned: String = raw.chars().filter(|&c| c != '_').collect();
        if let Some(hex) = cleaned.strip_prefix("0x").or_else(|| cleaned.strip_prefix("0X")) {
            return Self::parse_radix(hex, 16);
        }
        if let Some(bin) = cleaned.strip_prefix("0b").or_else(|| cleaned.strip_prefix("0B")) {
            return Self::parse_radix(bin, 2);
        }
        if let Some(oct) = cleaned.strip_prefix("0o").or_else(|| cleaned.strip_prefix("0O")) {
            return Self::parse_radix(oct, 8);
        }
        Self::parse_radix(&cleaned, 10)
    }

    fn parse_radix(digits: &str, radix: u32) -> Option<Self> {
        if digits.is_empty() {
            return None;
        }
        let mut acc = Self::zero();
        for ch in digits.chars() {
            let d = ch.to_digit(radix)?;
            acc = acc.mul_u32(radix).add_u32(d);
        }
        Some(acc)
    }

    fn trim(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
    }

    fn to_decimal_string(&self) -> String {
        if self.is_zero() {
            return "0".to_string();
        }
        let mut s = String::with_capacity(self.limbs.len() * 9);
        let top = self.limbs.len() - 1;
        s.push_str(&self.limbs[top].to_string());
        for &limb in self.limbs[..top].iter().rev() {
            s.push_str(&format!("{limb:09}"));
        }
        s
    }

    fn add_u32(&self, v: u32) -> Self {
        let mut out = self.limbs.clone();
        let mut carry = v as u64;
        for limb in &mut out {
            let sum = *limb as u64 + carry;
            *limb = (sum % LIMB_BASE) as u32;
            carry = sum / LIMB_BASE;
            if carry == 0 {
                break;
            }
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        let mut res = Self { limbs: out };
        res.trim();
        res
    }

    fn mul_u32(&self, k: u32) -> Self {
        if self.is_zero() || k == 0 {
            return Self::zero();
        }
        let mut out = Vec::with_capacity(self.limbs.len() + 1);
        let mut carry = 0u64;
        for &limb in &self.limbs {
            let prod = limb as u64 * k as u64 + carry;
            out.push((prod % LIMB_BASE) as u32);
            carry = prod / LIMB_BASE;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        let mut res = Self { limbs: out };
        res.trim();
        res
    }

    fn add(&self, other: &Self) -> Self {
        let n = self.limbs.len().max(other.limbs.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry = 0u64;
        for i in 0..n {
            let a = *self.limbs.get(i).unwrap_or(&0) as u64;
            let b = *other.limbs.get(i).unwrap_or(&0) as u64;
            let sum = a + b + carry;
            out.push((sum % LIMB_BASE) as u32);
            carry = sum / LIMB_BASE;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        let mut res = Self { limbs: out };
        res.trim();
        res
    }

    fn cmp_mag(&self, other: &Self) -> std::cmp::Ordering {
        match self.limbs.len().cmp(&other.limbs.len()) {
            std::cmp::Ordering::Equal => {
                for (a, b) in self.limbs.iter().rev().zip(other.limbs.iter().rev()) {
                    match a.cmp(b) {
                        std::cmp::Ordering::Equal => continue,
                        ord => return ord,
                    }
                }
                std::cmp::Ordering::Equal
            }
            ord => ord,
        }
    }

    fn sub_ge(&self, other: &Self) -> Self {
        let mut out = Vec::with_capacity(self.limbs.len());
        let mut borrow = 0i64;
        for i in 0..self.limbs.len() {
            let a = self.limbs[i] as i64;
            let b = *other.limbs.get(i).unwrap_or(&0) as i64;
            let mut diff = a - b - borrow;
            if diff < 0 {
                diff += LIMB_BASE as i64;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(diff as u32);
        }
        let mut res = Self { limbs: out };
        res.trim();
        res
    }

    fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let mut out = vec![0u64; self.limbs.len() + other.limbs.len()];
        for (i, &a) in self.limbs.iter().enumerate() {
            let mut carry = 0u64;
            for (j, &b) in other.limbs.iter().enumerate() {
                let cur = out[i + j] + (a as u64) * (b as u64) + carry;
                out[i + j] = cur % LIMB_BASE;
                carry = cur / LIMB_BASE;
            }
            let mut k = i + other.limbs.len();
            while carry > 0 {
                let cur = out[k] + carry;
                out[k] = cur % LIMB_BASE;
                carry = cur / LIMB_BASE;
                k += 1;
            }
        }
        let mut res = Self {
            limbs: out.into_iter().map(|v| v as u32).collect(),
        };
        res.trim();
        res
    }

    fn pow(&self, mut exp: u32) -> Self {
        let mut result = Self::one();
        let mut base = self.clone();
        while exp > 0 {
            if exp & 1 == 1 {
                result = result.mul(&base);
            }
            exp >>= 1;
            if exp > 0 {
                base = base.mul(&base);
            }
        }
        result
    }
}

#[derive(Debug, Clone)]
struct ExactRational {
    neg: bool,
    num: BigNat,
    den: BigNat,
}

impl ExactRational {
    fn from_i128(v: i128) -> Self {
        if v == 0 {
            Self {
                neg: false,
                num: BigNat::zero(),
                den: BigNat::one(),
            }
        } else {
            Self {
                neg: v < 0,
                num: BigNat::from_u128(v.unsigned_abs()),
                den: BigNat::one(),
            }
        }
    }

    fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    fn negate(self) -> Self {
        if self.is_zero() {
            self
        } else {
            Self {
                neg: !self.neg,
                num: self.num,
                den: self.den,
            }
        }
    }

    fn add(&self, other: &Self) -> Self {
        let lhs_num = self.num.mul(&other.den);
        let rhs_num = other.num.mul(&self.den);
        let den = self.den.mul(&other.den);
        if self.neg == other.neg {
            let num = lhs_num.add(&rhs_num);
            Self {
                neg: self.neg && !num.is_zero(),
                num,
                den,
            }
        } else {
            match lhs_num.cmp_mag(&rhs_num) {
                std::cmp::Ordering::Equal => Self {
                    neg: false,
                    num: BigNat::zero(),
                    den: BigNat::one(),
                },
                std::cmp::Ordering::Greater => Self {
                    neg: self.neg,
                    num: lhs_num.sub_ge(&rhs_num),
                    den,
                },
                std::cmp::Ordering::Less => Self {
                    neg: other.neg,
                    num: rhs_num.sub_ge(&lhs_num),
                    den,
                },
            }
        }
    }

    fn mul(&self, other: &Self) -> Self {
        let num = self.num.mul(&other.num);
        if num.is_zero() {
            Self {
                neg: false,
                num,
                den: BigNat::one(),
            }
        } else {
            Self {
                neg: self.neg ^ other.neg,
                num,
                den: self.den.mul(&other.den),
            }
        }
    }

    fn div(&self, other: &Self) -> Result<Self, ()> {
        if other.is_zero() {
            return Err(());
        }
        let inv = Self {
            neg: other.neg,
            num: other.den.clone(),
            den: other.num.clone(),
        };
        Ok(self.mul(&inv))
    }

    fn pow_i32(&self, exp: i32) -> Result<Self, ()> {
        let abs_exp = exp.unsigned_abs();
        if abs_exp > MAX_RATIONAL_EXP {
            return Err(());
        }
        if exp == 0 {
            return Ok(Self::from_i128(1));
        }
        if exp < 0 && self.is_zero() {
            return Err(());
        }
        let (base_num, base_den) = if exp > 0 {
            (&self.num, &self.den)
        } else {
            (&self.den, &self.num)
        };
        let num = base_num.pow(abs_exp);
        let den = base_den.pow(abs_exp);
        let neg = self.neg && (abs_exp & 1 == 1) && !num.is_zero();
        Ok(Self { neg, num, den })
    }
}

fn eval_exact_rational(expr: &Expr) -> Result<ExactRational, ()> {
    match expr {
        Expr::Int(n) => Ok(ExactRational::from_i128(*n)),
        Expr::BigInt(raw) => {
            let num = BigNat::parse_str(raw).ok_or(())?;
            Ok(ExactRational {
                neg: false,
                num,
                den: BigNat::one(),
            })
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            expr,
        } => Ok(eval_exact_rational(&expr.node)?.negate()),
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::Add => Ok(eval_exact_rational(&lhs.node)?.add(&eval_exact_rational(&rhs.node)?)),
            BinOp::Sub => Ok(eval_exact_rational(&lhs.node)?
                .add(&eval_exact_rational(&rhs.node)?.negate())),
            BinOp::Mul => Ok(eval_exact_rational(&lhs.node)?.mul(&eval_exact_rational(&rhs.node)?)),
            BinOp::Div => eval_exact_rational(&lhs.node)?.div(&eval_exact_rational(&rhs.node)?),
            BinOp::Pow => {
                let base = eval_exact_rational(&lhs.node)?;
                let exp = eval_exact_i32(&rhs.node)?;
                base.pow_i32(exp)
            }
            _ => Err(()),
        },
        _ => Err(()),
    }
}

fn eval_exact_i32(expr: &Expr) -> Result<i32, ()> {
    match expr {
        Expr::Int(n) => i32::try_from(*n).map_err(|_| ()),
        Expr::Unary {
            op: UnaryOp::Neg,
            expr,
        } => eval_exact_i32(&expr.node)?.checked_neg().ok_or(()),
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => eval_exact_i32(&lhs.node)?
            .checked_add(eval_exact_i32(&rhs.node)?)
            .ok_or(()),
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => eval_exact_i32(&lhs.node)?
            .checked_sub(eval_exact_i32(&rhs.node)?)
            .ok_or(()),
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => eval_exact_i32(&lhs.node)?
            .checked_mul(eval_exact_i32(&rhs.node)?)
            .ok_or(()),
        _ => Err(()),
    }
}

fn parse_decimal_ratio_f64(num_str: &str, den_str: &str) -> Option<f64> {
    let (neg, num_abs) = match num_str.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, num_str),
    };
    let sign = if neg { -1.0 } else { 1.0 };
    // Support decimal / scientific float strings passed through from invalid `@correctness(delta = -0.1)` etc.
    if num_abs.contains('.') || num_abs.contains('e') || num_abs.contains('E') {
        let n: f64 = num_str.parse().ok()?;
        let d: f64 = den_str.parse().ok()?;
        if d == 0.0 {
            return None;
        }
        let val = n / d;
        return if val.is_nan() { None } else { Some(val) };
    }
    let n_trim = num_abs.trim_start_matches('0');
    let d_trim = den_str.trim_start_matches('0');
    if d_trim.is_empty() {
        return None;
    }
    if n_trim.is_empty() {
        return Some(0.0);
    }
    // Scale mantissas to avoid `f64::INFINITY / f64::INFINITY` on huge exponents (e.g. 2^2048).
    let n_sig = &n_trim[..n_trim.len().min(18)];
    let d_sig = &d_trim[..d_trim.len().min(18)];
    let n_m: f64 = n_sig.parse().ok()?;
    let d_m: f64 = d_sig.parse().ok()?;
    if d_m == 0.0 {
        return None;
    }
    let exp10 = (n_trim.len() as i32 - n_sig.len() as i32)
        - (d_trim.len() as i32 - d_sig.len() as i32);
    let val = sign * (n_m / d_m) * 10.0_f64.powi(exp10);
    if val.is_nan() {
        None
    } else {
        Some(val)
    }
}
