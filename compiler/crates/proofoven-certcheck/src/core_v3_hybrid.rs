//! Spec 15 Slice 4 — Generic Functor Composition `HybridPKE(K: KEM, D: SymEnc)`
//! & 2-Step Hybrid Certificate Mirror (`ProofCertificateV3Hybrid`, `Gate G-S4`).
//!
//! Pure-Rust 1-to-1 mirror of `lean/ProofOven/Kernel/CoreV3Hybrid.lean` with
//! `#![forbid(unsafe_code)]`, strict JSON validation (`#[serde(deny_unknown_fields)]`
//! + duplicate-key prescan), BLAKE3 domain-separated digests, and standalone Lean 4
//! V3 hybrid module emission (`emit_lean_v3_hybrid_module`).
//! Fully `wasm32-unknown-unknown`-compatible.

use crate::cert::{is_valid_blake3_hex, prescan_strict_json};
use serde::{Deserialize, Serialize};

/// Required `schema_version` for `ProofCertificateV3Hybrid`.
pub const CORE_V3_HYBRID_SCHEMA_VERSION: u32 = 3;

/// Required `kind` discriminator for `ProofCertificateV3Hybrid`.
pub const CORE_V3_HYBRID_KIND: &str = "hybrid_kem_dem";

/// Maximum AST depth of any `HybridExpr` accepted by `check_hybrid_cert_v3`.
pub const MAX_HYBRID_EXPR_DEPTH: usize = 128;

/// Maximum AST node count of any `HybridExpr` accepted by `check_hybrid_cert_v3`.
pub const MAX_HYBRID_EXPR_NODES: usize = 4_096;

/// Maximum number of declared assumptions accepted by `check_hybrid_cert_v3`.
pub const MAX_HYBRID_ASSUMPTIONS: usize = 256;

// ============================================================================
// 1. Deep-Embedded HybridExpr & HybridGame AST (1-to-1 mirror of CoreV3Hybrid.lean)
// ============================================================================

/// Deep-embedded ciphertext/challenge expression for generic `HybridPKE(K, D)`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum HybridExpr {
    KemPk,
    KemCt,
    KemSsReal,
    KemSsIdeal,
    DemEncrypt {
        key: Box<HybridExpr>,
        msg: Box<HybridExpr>,
    },
    DemIdealCt,
    PlainMsg,
    ConstKey,
    Pair {
        a: Box<HybridExpr>,
        b: Box<HybridExpr>,
    },
    WrongHybridOp {
        tag: String,
    },
}

impl HybridExpr {
    /// Helper constructor for `Pair(a, b)`.
    pub fn pair(a: HybridExpr, b: HybridExpr) -> Self {
        Self::Pair {
            a: Box::new(a),
            b: Box::new(b),
        }
    }

    /// Helper constructor for `DemEncrypt(key, msg)`.
    pub fn dem_encrypt(key: HybridExpr, msg: HybridExpr) -> Self {
        Self::DemEncrypt {
            key: Box::new(key),
            msg: Box::new(msg),
        }
    }

    /// Canonical `G0` (`gameReal`): `Pair(KemCt, DemEncrypt(KemSsReal, PlainMsg))`.
    pub fn canonical_real() -> Self {
        Self::pair(
            Self::KemCt,
            Self::dem_encrypt(Self::KemSsReal, Self::PlainMsg),
        )
    }

    /// Canonical `G1` (`gameH1`): `Pair(KemCt, DemEncrypt(KemSsIdeal, PlainMsg))`.
    pub fn canonical_h1() -> Self {
        Self::pair(
            Self::KemCt,
            Self::dem_encrypt(Self::KemSsIdeal, Self::PlainMsg),
        )
    }

    /// Canonical `G2` (`gameIdeal`): `Pair(KemCt, DemIdealCt)`.
    pub fn canonical_ideal() -> Self {
        Self::pair(Self::KemCt, Self::DemIdealCt)
    }
}

/// Canonical 2-step hybrid games (`G0 → G1 → G2`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum HybridGame {
    GameReal,
    GameH1,
    GameIdeal,
}

impl HybridGame {
    /// Return the canonical `HybridExpr` for this hybrid game.
    pub fn expr(self) -> HybridExpr {
        match self {
            HybridGame::GameReal => HybridExpr::canonical_real(),
            HybridGame::GameH1 => HybridExpr::canonical_h1(),
            HybridGame::GameIdeal => HybridExpr::canonical_ideal(),
        }
    }
}

// ============================================================================
// 2. ProofCertificateV3Hybrid, BLAKE3 Digest, and CertCheckResultV3Hybrid
// ============================================================================

/// Canonical Spec 15 Slice 4 generic KEM-DEM hybrid certificate (`ProofCertificateV3Hybrid`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProofCertificateV3Hybrid {
    pub schema_version: u32,
    pub kind: String,
    #[serde(default)]
    pub theorem_name: String,
    pub scheme_name: String,
    #[serde(default)]
    pub notion_name: String,
    pub kem_param: String,
    pub dem_param: String,
    pub real_cipher_expr: HybridExpr,
    pub h1_cipher_expr: HybridExpr,
    pub ideal_cipher_expr: HybridExpr,
    pub assumptions: Vec<String>,
    pub claimed_kem_coeff: u64,
    pub claimed_dem_coeff: u64,
    pub core_blake3: String,
}

#[derive(Serialize)]
struct HybridDigestPayload<'a> {
    schema_version: u32,
    kind: &'a str,
    theorem_name: &'a str,
    scheme_name: &'a str,
    notion_name: &'a str,
    kem_param: &'a str,
    dem_param: &'a str,
    real_cipher_expr: &'a HybridExpr,
    h1_cipher_expr: &'a HybridExpr,
    ideal_cipher_expr: &'a HybridExpr,
    assumptions: &'a [String],
    claimed_kem_coeff: u64,
    claimed_dem_coeff: u64,
}

impl ProofCertificateV3Hybrid {
    /// Build and seal an honest `HybridPKE(K, D)` certificate for the given
    /// scheme and component assumption names (defaulting `theorem_name` to
    /// `"{scheme_name}_ind_cpa"` and `notion_name` to `"IND_CPA"`).
    pub fn honest_instantiation(
        scheme_name: impl Into<String>,
        kem_param: impl Into<String>,
        dem_param: impl Into<String>,
        claimed_kem_coeff: u64,
        claimed_dem_coeff: u64,
    ) -> Self {
        let scheme_name = scheme_name.into();
        let kem = kem_param.into();
        let dem = dem_param.into();
        let theorem_name = format!("{scheme_name}_ind_cpa");
        let mut cert = Self {
            schema_version: CORE_V3_HYBRID_SCHEMA_VERSION,
            kind: CORE_V3_HYBRID_KIND.to_string(),
            theorem_name,
            scheme_name,
            notion_name: "IND_CPA".to_string(),
            kem_param: kem.clone(),
            dem_param: dem.clone(),
            real_cipher_expr: HybridExpr::canonical_real(),
            h1_cipher_expr: HybridExpr::canonical_h1(),
            ideal_cipher_expr: HybridExpr::canonical_ideal(),
            assumptions: vec![kem, dem],
            claimed_kem_coeff,
            claimed_dem_coeff,
            core_blake3: String::new(),
        };
        cert.seal_core_blake3();
        cert
    }

    /// Set explicit `theorem_name` and `notion_name` and re-seal `core_blake3`.
    pub fn with_theorem_and_notion(
        mut self,
        theorem_name: impl Into<String>,
        notion_name: impl Into<String>,
    ) -> Self {
        self.theorem_name = theorem_name.into();
        self.notion_name = notion_name.into();
        self.seal_core_blake3();
        self
    }

    /// Compute and populate `self.core_blake3` over all semantic fields.
    pub fn seal_core_blake3(&mut self) {
        self.core_blake3 = compute_hybrid_v3_blake3(self);
    }
}

/// Structured result returned by `check_hybrid_cert_v3` and `check_hybrid_cert_v3_json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CertCheckResultV3Hybrid {
    pub accepted: bool,
    pub core_blake3: String,
    pub kem_coeff_checked: u64,
    pub dem_coeff_checked: u64,
    pub error: Option<String>,
}

impl CertCheckResultV3Hybrid {
    fn accept(core_blake3: String, kem_coeff_checked: u64, dem_coeff_checked: u64) -> Self {
        Self {
            accepted: true,
            core_blake3,
            kem_coeff_checked,
            dem_coeff_checked,
            error: None,
        }
    }

    fn reject(core_blake3: String, error: impl Into<String>) -> Self {
        Self {
            accepted: false,
            core_blake3,
            kem_coeff_checked: 0,
            dem_coeff_checked: 0,
            error: Some(error.into()),
        }
    }
}

/// Compute the deterministic 64-char hex BLAKE3 digest over all semantic fields
/// of `ProofCertificateV3Hybrid` (excluding `core_blake3` itself).
pub fn compute_hybrid_v3_blake3(cert: &ProofCertificateV3Hybrid) -> String {
    let payload = HybridDigestPayload {
        schema_version: cert.schema_version,
        kind: &cert.kind,
        theorem_name: &cert.theorem_name,
        scheme_name: &cert.scheme_name,
        notion_name: &cert.notion_name,
        kem_param: &cert.kem_param,
        dem_param: &cert.dem_param,
        real_cipher_expr: &cert.real_cipher_expr,
        h1_cipher_expr: &cert.h1_cipher_expr,
        ideal_cipher_expr: &cert.ideal_cipher_expr,
        assumptions: &cert.assumptions,
        claimed_kem_coeff: cert.claimed_kem_coeff,
        claimed_dem_coeff: cert.claimed_dem_coeff,
    };
    let bytes = serde_json::to_vec(&payload).unwrap_or_default();
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"ProofOven.ProofCertificateV3Hybrid.CoreDigest:");
    hasher.update(&bytes);
    hasher.finalize().to_hex().to_string()
}

// ============================================================================
// 3. Resource-Limit Checks & Exact Kernel Verifier (1-to-1 mirror of CoreV3Hybrid.lean)
// ============================================================================

fn validate_hybrid_expr_limits(label: &str, expr: &HybridExpr) -> Result<usize, String> {
    let mut stack: Vec<(&HybridExpr, usize)> = vec![(expr, 1)];
    let mut nodes: usize = 0;
    while let Some((e, depth)) = stack.pop() {
        if depth > MAX_HYBRID_EXPR_DEPTH {
            return Err(format!(
                "{} depth {} exceeds limit {}",
                label, depth, MAX_HYBRID_EXPR_DEPTH
            ));
        }
        nodes = nodes.saturating_add(1);
        if nodes > MAX_HYBRID_EXPR_NODES {
            return Err(format!(
                "{} node count {} exceeds limit {}",
                label, nodes, MAX_HYBRID_EXPR_NODES
            ));
        }
        match e {
            HybridExpr::KemPk
            | HybridExpr::KemCt
            | HybridExpr::KemSsReal
            | HybridExpr::KemSsIdeal
            | HybridExpr::DemIdealCt
            | HybridExpr::PlainMsg
            | HybridExpr::ConstKey
            | HybridExpr::WrongHybridOp { .. } => {}
            HybridExpr::DemEncrypt { key, msg } => {
                stack.push((msg, depth + 1));
                stack.push((key, depth + 1));
            }
            HybridExpr::Pair { a, b } => {
                stack.push((b, depth + 1));
                stack.push((a, depth + 1));
            }
        }
    }
    Ok(nodes)
}

/// Exact natural absolute difference `|x - y|` (mirrors `natDist` in `CoreV3Hybrid.lean`).
pub fn nat_dist(x: u128, y: u128) -> u128 {
    x.abs_diff(y)
}

/// Verify a `ProofCertificateV3Hybrid` against the exact rules of `checkHybridCertV3`
/// in `CoreV3Hybrid.lean`, plus strict schema version, kind, resource limits, and BLAKE3 digest.
pub fn check_hybrid_cert_v3(cert: &ProofCertificateV3Hybrid) -> CertCheckResultV3Hybrid {
    let computed_digest = compute_hybrid_v3_blake3(cert);

    if cert.schema_version != CORE_V3_HYBRID_SCHEMA_VERSION {
        return CertCheckResultV3Hybrid::reject(
            computed_digest,
            format!(
                "invalid schema_version: found {}, expected {}",
                cert.schema_version, CORE_V3_HYBRID_SCHEMA_VERSION
            ),
        );
    }

    if cert.kind != CORE_V3_HYBRID_KIND {
        return CertCheckResultV3Hybrid::reject(
            computed_digest,
            format!(
                "invalid certificate kind: found `{}`, expected `{}`",
                cert.kind, CORE_V3_HYBRID_KIND
            ),
        );
    }

    for (field, val) in [
        ("theorem_name", cert.theorem_name.as_str()),
        ("scheme_name", cert.scheme_name.as_str()),
        ("notion_name", cert.notion_name.as_str()),
        ("kem_param", cert.kem_param.as_str()),
        ("dem_param", cert.dem_param.as_str()),
    ] {
        if val.trim().is_empty() {
            return CertCheckResultV3Hybrid::reject(
                computed_digest,
                format!("certificate field `{}` must be non-empty", field),
            );
        }
    }

    // G2 (`RT-1-4`, `RT-2-5`): CoreV3Hybrid strictly certifies `IND_CPA` for HybridPKE(K, D);
    // reject forged notion claims such as `IND_CCA2`, empty strings, or any other notion.
    if cert.notion_name != "IND_CPA" {
        return CertCheckResultV3Hybrid::reject(
            computed_digest,
            format!(
                "invalid Slice 4 notion_name `{}`: CoreV3Hybrid only certifies `IND_CPA`",
                cert.notion_name
            ),
        );
    }

    if cert.assumptions.len() > MAX_HYBRID_ASSUMPTIONS {
        return CertCheckResultV3Hybrid::reject(
            computed_digest,
            format!(
                "assumptions length {} exceeds limit {}",
                cert.assumptions.len(),
                MAX_HYBRID_ASSUMPTIONS
            ),
        );
    }

    if let Err(err) = validate_hybrid_expr_limits("real_cipher_expr", &cert.real_cipher_expr)
        .and_then(|_| validate_hybrid_expr_limits("h1_cipher_expr", &cert.h1_cipher_expr))
        .and_then(|_| validate_hybrid_expr_limits("ideal_cipher_expr", &cert.ideal_cipher_expr))
    {
        return CertCheckResultV3Hybrid::reject(computed_digest, err);
    }

    if !is_valid_blake3_hex(&cert.core_blake3) || cert.core_blake3 != computed_digest {
        return CertCheckResultV3Hybrid::reject(
            computed_digest.clone(),
            format!(
                "core_blake3 mismatch: claimed `{}`, computed `{}`",
                cert.core_blake3, computed_digest
            ),
        );
    }

    if cert.kem_param == cert.dem_param {
        return CertCheckResultV3Hybrid::reject(
            computed_digest,
            format!(
                "kem_param and dem_param must be distinct assumptions, both were `{}`",
                cert.kem_param
            ),
        );
    }

    // Condition 1: G0 real hybrid ciphertext must be Pair(KemCt, DemEncrypt(KemSsReal, PlainMsg)).
    if cert.real_cipher_expr != HybridExpr::canonical_real() {
        return CertCheckResultV3Hybrid::reject(
            computed_digest,
            format!(
                "real_cipher_expr invalid for HybridPKE(K, D): expected Pair(KemCt, DemEncrypt(KemSsReal, PlainMsg)), got {:?}",
                cert.real_cipher_expr
            ),
        );
    }

    // Condition 2: G1 intermediate hybrid must replace KemSsReal with KemSsIdeal.
    if cert.h1_cipher_expr != HybridExpr::canonical_h1() {
        return CertCheckResultV3Hybrid::reject(
            computed_digest,
            format!(
                "h1_cipher_expr invalid for KEM real->ideal hop: expected Pair(KemCt, DemEncrypt(KemSsIdeal, PlainMsg)), got {:?}",
                cert.h1_cipher_expr
            ),
        );
    }

    // Condition 3: G2 ideal hybrid must replace DemEncrypt(KemSsIdeal, PlainMsg) with DemIdealCt.
    if cert.ideal_cipher_expr != HybridExpr::canonical_ideal() {
        return CertCheckResultV3Hybrid::reject(
            computed_digest,
            format!(
                "ideal_cipher_expr invalid for DEM real->ideal hop: expected Pair(KemCt, DemIdealCt), got {:?}",
                cert.ideal_cipher_expr
            ),
        );
    }

    // Condition 4: Both KEM and DEM advantage coefficients must be >= 1.
    if cert.claimed_kem_coeff < 1 {
        return CertCheckResultV3Hybrid::reject(
            computed_digest,
            "claimed_kem_coeff must be >= 1 (cannot omit Adv(KEM) term from hybrid bound)",
        );
    }
    if cert.claimed_dem_coeff < 1 {
        return CertCheckResultV3Hybrid::reject(
            computed_digest,
            "claimed_dem_coeff must be >= 1 (cannot omit Adv(DEM) term from hybrid bound)",
        );
    }

    // Condition 5: Both KEM and DEM assumptions must be declared in `assumptions`.
    if !cert.assumptions.iter().any(|a| a == &cert.kem_param) {
        return CertCheckResultV3Hybrid::reject(
            computed_digest,
            format!(
                "KEM assumption `{}` is not declared in `assumptions`",
                cert.kem_param
            ),
        );
    }
    if !cert.assumptions.iter().any(|a| a == &cert.dem_param) {
        return CertCheckResultV3Hybrid::reject(
            computed_digest,
            format!(
                "DEM assumption `{}` is not declared in `assumptions`",
                cert.dem_param
            ),
        );
    }

    CertCheckResultV3Hybrid::accept(
        computed_digest,
        cert.claimed_kem_coeff,
        cert.claimed_dem_coeff,
    )
}

/// Strictly parse (rejecting duplicate JSON keys, unknown fields, excessive depth/size,
/// and trailing garbage) and verify a `ProofCertificateV3Hybrid` JSON payload.
pub fn check_hybrid_cert_v3_json(json: &str) -> CertCheckResultV3Hybrid {
    let raw_digest = blake3::hash(json.as_bytes()).to_hex().to_string();

    if let Err(reason) = prescan_strict_json(json) {
        return CertCheckResultV3Hybrid::reject(
            raw_digest,
            format!("strict JSON prescan rejected payload: {}", reason),
        );
    }

    match serde_json::from_str::<ProofCertificateV3Hybrid>(json) {
        Ok(cert) => check_hybrid_cert_v3(&cert),
        Err(err) => CertCheckResultV3Hybrid::reject(
            raw_digest,
            format!("malformed ProofCertificateV3Hybrid JSON: {}", err),
        ),
    }
}

// ============================================================================
// 4. Standalone Lean 4 V3 Hybrid Module Emitter (`emit_lean_v3_hybrid_module`)
// ============================================================================

fn lean_quote(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn emit_lean_hybrid_expr(e: &HybridExpr) -> String {
    match e {
        HybridExpr::KemPk => ".kemPk".to_string(),
        HybridExpr::KemCt => ".kemCt".to_string(),
        HybridExpr::KemSsReal => ".kemSsReal".to_string(),
        HybridExpr::KemSsIdeal => ".kemSsIdeal".to_string(),
        HybridExpr::DemEncrypt { key, msg } => {
            format!(
                "(.demEncrypt {} {})",
                emit_lean_hybrid_expr(key),
                emit_lean_hybrid_expr(msg)
            )
        }
        HybridExpr::DemIdealCt => ".demIdealCt".to_string(),
        HybridExpr::PlainMsg => ".plainMsg".to_string(),
        HybridExpr::ConstKey => ".constKey".to_string(),
        HybridExpr::Pair { a, b } => {
            format!(
                "(.pair {} {})",
                emit_lean_hybrid_expr(a),
                emit_lean_hybrid_expr(b)
            )
        }
        HybridExpr::WrongHybridOp { tag } => {
            format!("(.wrongHybridOp {})", lean_quote(tag))
        }
    }
}

/// Emit a standalone Lean 4 module importing `ProofOven.Kernel.CoreV3Hybrid`, defining
/// `def cert : HybridCertV3 := ...`, proving `cert_valid` by `decide`, deriving
/// `hybrid_security_theorem` via `checkHybridCertV3_sound`, and auditing `#print axioms`.
pub fn emit_lean_v3_hybrid_module(cert: &ProofCertificateV3Hybrid) -> String {
    let assumptions_lean: Vec<String> = cert.assumptions.iter().map(|s| lean_quote(s)).collect();
    let mut out = String::new();
    let theorem_name = crate::core_v3::sanitize_lean_block_comment_field(&cert.theorem_name);
    let scheme_name = crate::core_v3::sanitize_lean_block_comment_field(&cert.scheme_name);
    let notion_name = crate::core_v3::sanitize_lean_block_comment_field(&cert.notion_name);
    let kem_param = crate::core_v3::sanitize_lean_block_comment_field(&cert.kem_param);
    let dem_param = crate::core_v3::sanitize_lean_block_comment_field(&cert.dem_param);
    let claimed_kem_coeff = cert.claimed_kem_coeff;
    let claimed_dem_coeff = cert.claimed_dem_coeff;
    let core_blake3 = crate::core_v3::sanitize_lean_block_comment_field(&cert.core_blake3);
    out.push_str("/-\n");
    out.push_str("  Generated by proofoven-certcheck::core_v3_hybrid::emit_lean_v3_hybrid_module\n");
    out.push_str(&format!(
        "  Theorem: {} ({})\n",
        theorem_name, notion_name
    ));
    out.push_str(&format!(
        "  Scheme: {} (KEM = {}, DEM = {})\n",
        scheme_name, kem_param, dem_param
    ));
    out.push_str(&format!(
        "  Bound: {} * Adv({}) + {} * Adv({})\n",
        claimed_kem_coeff, kem_param, claimed_dem_coeff, dem_param
    ));
    out.push_str(&format!("  Core BLAKE3: {}\n", core_blake3));
    out.push_str("-/\n\n");
    out.push_str("import ProofOven.Kernel.CoreV3Hybrid\n\n");
    out.push_str("open ProofOven.Kernel.CoreV3Hybrid\n\n");
    out.push_str("def cert : HybridCertV3 := {\n");
    out.push_str(&format!("  schemaVersion := {},\n", cert.schema_version));
    out.push_str(&format!("  kind := {},\n", lean_quote(&cert.kind)));
    out.push_str(&format!(
        "  theoremName := {},\n",
        lean_quote(&cert.theorem_name)
    ));
    out.push_str(&format!(
        "  schemeName := {},\n",
        lean_quote(&cert.scheme_name)
    ));
    out.push_str(&format!(
        "  notionName := {},\n",
        lean_quote(&cert.notion_name)
    ));
    out.push_str(&format!(
        "  kemParam := {},\n",
        lean_quote(&cert.kem_param)
    ));
    out.push_str(&format!(
        "  demParam := {},\n",
        lean_quote(&cert.dem_param)
    ));
    out.push_str(&format!(
        "  realCipherExpr := {},\n",
        emit_lean_hybrid_expr(&cert.real_cipher_expr)
    ));
    out.push_str(&format!(
        "  h1CipherExpr := {},\n",
        emit_lean_hybrid_expr(&cert.h1_cipher_expr)
    ));
    out.push_str(&format!(
        "  idealCipherExpr := {},\n",
        emit_lean_hybrid_expr(&cert.ideal_cipher_expr)
    ));
    out.push_str(&format!(
        "  assumptions := [{}],\n",
        assumptions_lean.join(", ")
    ));
    out.push_str(&format!(
        "  claimedKemCoeff := {},\n",
        cert.claimed_kem_coeff
    ));
    out.push_str(&format!(
        "  claimedDemCoeff := {},\n",
        cert.claimed_dem_coeff
    ));
    out.push_str(&format!(
        "  coreDigest := {}\n",
        lean_quote(&cert.core_blake3)
    ));
    out.push_str("}\n\n");
    out.push_str("theorem cert_valid : checkHybridCertV3 cert = true := by decide\n\n");
    out.push_str(
        "theorem hybrid_security_theorem (M : KemDemModel) :\n  \
         natDist (evalHybridGame M cert.realCipherExpr) (evalHybridGame M cert.idealCipherExpr) ≤\n    \
         cert.claimedKemCoeff * kemAdv M + cert.claimedDemCoeff * demAdv M :=\n  \
         checkHybridCertV3_sound cert cert_valid M\n\n",
    );
    out.push_str("#print axioms hybrid_security_theorem\n");
    out
}
