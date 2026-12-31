#![forbid(unsafe_code)]
//! Spec 15 Slice 2 — PRF-MAC EUF-CMA semantic kernel mirror (`ProofCertificateV3Mac`),
//! exact certificate checker (`check_mac_cert_v3`, `check_mac_cert_v3_json`),
//! small-instance finite EUF-CMA executor (`eval_euf_cma_fin_rust`), and standalone
//! Lean 4 V3 MAC module emitter (`emit_lean_v3_mac_module`).
//!
//! Mirrors `lean/ProofOven/Kernel/CoreV3Mac.lean` 1-to-1 with zero unsafe code and
//! full `wasm32-unknown-unknown` compatibility.

use crate::cert::{is_valid_blake3_hex, prescan_strict_json};
use num_bigint::BigUint;
use num_traits::Zero;
use serde::{Deserialize, Serialize};

/// Required `schema_version` for `ProofCertificateV3Mac`.
pub const CORE_V3_MAC_SCHEMA_VERSION: u32 = 3;

/// Required `kind` discriminator for Slice 2 EUF-CMA certificates.
pub const CORE_V3_MAC_KIND: &str = "euf_cma";

/// Maximum `tag_bits` accepted by `check_mac_cert_v3` (prevents OOM on `2^tag_bits`).
pub const MAX_MAC_TAG_BITS: u32 = 4_096;

/// Maximum AST depth of any `MacExpr` accepted by `check_mac_cert_v3`.
pub const MAX_MAC_EXPR_DEPTH: usize = 128;

/// Maximum AST node count of any `MacExpr` accepted by `check_mac_cert_v3`.
pub const MAX_MAC_EXPR_NODES: usize = 4_096;

/// Maximum decimal digits permitted in `claimed_guess_num` / `claimed_guess_den`.
pub const MAX_MAC_DECIMAL_DIGITS: usize = 2_048;

// ============================================================================
// 1. Deep-Embedded MAC AST & Scheme Core (1-to-1 mirror of CoreV3Mac.lean)
// ============================================================================

/// Deep-embedded MAC expression AST mirroring `ProofOven.Kernel.CoreV3Mac.MacExpr`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum MacExpr {
    Msg,
    Key,
    TagArg,
    ConstTag(u64),
    PrfEval(Box<MacExpr>, Box<MacExpr>),
    LeakPair(Box<MacExpr>, Box<MacExpr>),
    EqTag(Box<MacExpr>, Box<MacExpr>),
    WrongMacOp(String),
}

/// Returns `true` iff `MacExpr::Key` appears anywhere outside the key-position of
/// `MacExpr::PrfEval(MacExpr::Key, _)`. Mirrors `usesKeyOutsidePrf` in `CoreV3Mac.lean`.
pub fn uses_key_outside_prf(expr: &MacExpr) -> bool {
    match expr {
        MacExpr::Msg | MacExpr::TagArg | MacExpr::ConstTag(_) | MacExpr::WrongMacOp(_) => false,
        MacExpr::Key => true,
        MacExpr::PrfEval(k, m) => {
            let bad_k = match k.as_ref() {
                MacExpr::Key => false,
                other => uses_key_outside_prf(other),
            };
            bad_k || uses_key_outside_prf(m)
        }
        MacExpr::LeakPair(tag, leak) => uses_key_outside_prf(tag) || uses_key_outside_prf(leak),
        MacExpr::EqTag(a, b) => uses_key_outside_prf(a) || uses_key_outside_prf(b),
    }
}

/// Canonical honest PRF-MAC tag expression: `PrfEval(Key, Msg)`.
pub fn canonical_prf_tag_expr() -> MacExpr {
    MacExpr::PrfEval(Box::new(MacExpr::Key), Box::new(MacExpr::Msg))
}

/// Canonical honest PRF-MAC verify expression: `EqTag(TagArg, PrfEval(Key, Msg))`.
pub fn canonical_prf_verify_expr() -> MacExpr {
    MacExpr::EqTag(Box::new(MacExpr::TagArg), Box::new(canonical_prf_tag_expr()))
}

/// Deep-embedded MAC scheme core mirroring `ProofOven.Kernel.CoreV3Mac.MacSchemeCore`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MacSchemeCore {
    pub tag_expr: MacExpr,
    pub verify_expr: MacExpr,
    pub checks_fresh_msg: bool,
}

impl MacSchemeCore {
    /// Canonical honest PRF-MAC scheme.
    pub fn honest_prf_mac() -> Self {
        Self {
            tag_expr: canonical_prf_tag_expr(),
            verify_expr: canonical_prf_verify_expr(),
            checks_fresh_msg: true,
        }
    }

    /// Computed directly from `tag_expr`: returns `true` iff the Tag oracle leaks `key`.
    pub fn oracle_leaks_key(&self) -> bool {
        uses_key_outside_prf(&self.tag_expr)
    }

    /// Returns `true` iff `verify_expr == EqTag(TagArg, PrfEval(Key, Msg))`.
    pub fn verify_checks_prf(&self) -> bool {
        self.verify_expr == canonical_prf_verify_expr()
    }
}

// ============================================================================
// 2. ProofCertificateV3Mac, BLAKE3 Digest, and CertCheckResultV3Mac
// ============================================================================

/// Canonical Spec 15 Slice 2 PRF-MAC EUF-CMA certificate (`ProofCertificateV3Mac`).
///
/// Arbitrary-precision guessing bounds `claimed_guess_num` and `claimed_guess_den` are
/// encoded as base-10 unsigned decimal strings so `2^128` (and larger) never overflow `u64`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProofCertificateV3Mac {
    pub schema_version: u32,
    pub kind: String,
    pub theorem_name: String,
    pub scheme_name: String,
    pub notion_name: String,
    pub assumption_name: String,
    pub reduction_name: String,
    pub tag_expr: MacExpr,
    pub verify_expr: MacExpr,
    pub checks_fresh_msg: bool,
    pub tag_bits: u32,
    pub q_t: u64,
    pub q_v: u64,
    pub claimed_guess_num: String,
    pub claimed_guess_den: String,
    pub core_blake3: String,
}

#[derive(Serialize)]
struct MacV3DigestPayload<'a> {
    schema_version: u32,
    kind: &'a str,
    theorem_name: &'a str,
    scheme_name: &'a str,
    notion_name: &'a str,
    assumption_name: &'a str,
    reduction_name: &'a str,
    tag_expr: &'a MacExpr,
    verify_expr: &'a MacExpr,
    checks_fresh_msg: bool,
    tag_bits: u32,
    q_t: u64,
    q_v: u64,
    claimed_guess_num: &'a str,
    claimed_guess_den: &'a str,
}

/// Compute the deterministic 64-char hex BLAKE3 digest over all semantic fields of
/// `ProofCertificateV3Mac` (excluding `core_blake3` itself).
pub fn compute_mac_v3_blake3(cert: &ProofCertificateV3Mac) -> String {
    let payload = MacV3DigestPayload {
        schema_version: cert.schema_version,
        kind: &cert.kind,
        theorem_name: &cert.theorem_name,
        scheme_name: &cert.scheme_name,
        notion_name: &cert.notion_name,
        assumption_name: &cert.assumption_name,
        reduction_name: &cert.reduction_name,
        tag_expr: &cert.tag_expr,
        verify_expr: &cert.verify_expr,
        checks_fresh_msg: cert.checks_fresh_msg,
        tag_bits: cert.tag_bits,
        q_t: cert.q_t,
        q_v: cert.q_v,
        claimed_guess_num: &cert.claimed_guess_num,
        claimed_guess_den: &cert.claimed_guess_den,
    };
    let bytes = serde_json::to_vec(&payload).unwrap_or_default();
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"ProofOven.ProofCertificateV3Mac.CoreDigest:");
    hasher.update(&bytes);
    hasher.finalize().to_hex().to_string()
}

impl ProofCertificateV3Mac {
    /// Populate `self.core_blake3` from the canonical semantic digest.
    pub fn seal_core_blake3(&mut self) {
        self.core_blake3 = compute_mac_v3_blake3(self);
    }

    /// Extract the underlying `MacSchemeCore`.
    pub fn to_scheme(&self) -> MacSchemeCore {
        MacSchemeCore {
            tag_expr: self.tag_expr.clone(),
            verify_expr: self.verify_expr.clone(),
            checks_fresh_msg: self.checks_fresh_msg,
        }
    }
}

/// Structured result returned by `check_mac_cert_v3` and `check_mac_cert_v3_json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CertCheckResultV3Mac {
    pub accepted: bool,
    pub core_blake3: String,
    pub tag_bits: u32,
    pub q_t: u64,
    pub q_v: u64,
    pub error: Option<String>,
}

impl CertCheckResultV3Mac {
    fn accept(core_blake3: String, tag_bits: u32, q_t: u64, q_v: u64) -> Self {
        Self {
            accepted: true,
            core_blake3,
            tag_bits,
            q_t,
            q_v,
            error: None,
        }
    }

    fn reject(
        core_blake3: String,
        tag_bits: u32,
        q_t: u64,
        q_v: u64,
        error: impl Into<String>,
    ) -> Self {
        Self {
            accepted: false,
            core_blake3,
            tag_bits,
            q_t,
            q_v,
            error: Some(error.into()),
        }
    }
}

// ============================================================================
// 3. Static Resource-Limit & BigUint Parsing Helpers
// ============================================================================

fn validate_mac_expr_limits(label: &str, expr: &MacExpr) -> Result<(), String> {
    let mut stack: Vec<(&MacExpr, usize)> = vec![(expr, 1)];
    let mut nodes: usize = 0;
    while let Some((e, depth)) = stack.pop() {
        if depth > MAX_MAC_EXPR_DEPTH {
            return Err(format!(
                "{} depth {} exceeds limit {}",
                label, depth, MAX_MAC_EXPR_DEPTH
            ));
        }
        nodes = nodes.saturating_add(1);
        if nodes > MAX_MAC_EXPR_NODES {
            return Err(format!(
                "{} node count {} exceeds limit {}",
                label, nodes, MAX_MAC_EXPR_NODES
            ));
        }
        match e {
            MacExpr::Msg | MacExpr::Key | MacExpr::TagArg | MacExpr::ConstTag(_) => {}
            MacExpr::WrongMacOp(_) => {}
            MacExpr::PrfEval(a, b) | MacExpr::LeakPair(a, b) | MacExpr::EqTag(a, b) => {
                stack.push((b, depth + 1));
                stack.push((a, depth + 1));
            }
        }
    }
    Ok(())
}

fn parse_decimal_biguint(field: &str, raw: &str) -> Result<BigUint, String> {
    if raw.is_empty() {
        return Err(format!("{} must be a non-empty decimal integer", field));
    }
    if raw.len() > MAX_MAC_DECIMAL_DIGITS {
        return Err(format!(
            "{} decimal length {} exceeds limit {}",
            field,
            raw.len(),
            MAX_MAC_DECIMAL_DIGITS
        ));
    }
    if !raw.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!(
            "{} contains non-ASCII-digit characters: {:?}",
            field, raw
        ));
    }
    BigUint::parse_bytes(raw.as_bytes(), 10)
        .ok_or_else(|| format!("failed to parse {} as unsigned decimal integer", field))
}

// ============================================================================
// 4. Certificate Checker (`check_mac_cert_v3`, `check_mac_cert_v3_json`)
// ============================================================================

/// Verify a `ProofCertificateV3Mac`, mirroring `CoreV3Mac.lean`'s `checkEufCmaCertV3`
/// 1-to-1 plus BLAKE3 digest binding and arbitrary-precision `BigUint` bound checking.
pub fn check_mac_cert_v3(cert: &ProofCertificateV3Mac) -> CertCheckResultV3Mac {
    let computed_digest = compute_mac_v3_blake3(cert);

    if cert.schema_version != CORE_V3_MAC_SCHEMA_VERSION {
        return CertCheckResultV3Mac::reject(
            computed_digest,
            cert.tag_bits,
            cert.q_t,
            cert.q_v,
            format!(
                "invalid schema_version: found {}, expected {}",
                cert.schema_version, CORE_V3_MAC_SCHEMA_VERSION
            ),
        );
    }

    if cert.kind != CORE_V3_MAC_KIND {
        return CertCheckResultV3Mac::reject(
            computed_digest,
            cert.tag_bits,
            cert.q_t,
            cert.q_v,
            format!(
                "invalid certificate kind: found {:?}, expected {:?}",
                cert.kind, CORE_V3_MAC_KIND
            ),
        );
    }

    for (name, val) in [
        ("theorem_name", cert.theorem_name.as_str()),
        ("scheme_name", cert.scheme_name.as_str()),
        ("notion_name", cert.notion_name.as_str()),
        ("assumption_name", cert.assumption_name.as_str()),
        ("reduction_name", cert.reduction_name.as_str()),
    ] {
        if val.trim().is_empty() {
            return CertCheckResultV3Mac::reject(
                computed_digest,
                cert.tag_bits,
                cert.q_t,
                cert.q_v,
                format!("certificate field `{}` must be non-empty", name),
            );
        }
    }

    // W1-P2-06: Slice 2 `CoreV3Mac` strictly certifies MAC unforgeability (`EUF_CMA` / `UF_CMA`)
    // from a `PRF` assumption; reject forged notion/assumption metadata claims (e.g. `"IND_CCA2"` or `"NONE"`).
    if cert.notion_name != "EUF_CMA" && cert.notion_name != "UF_CMA" {
        return CertCheckResultV3Mac::reject(
            computed_digest,
            cert.tag_bits,
            cert.q_t,
            cert.q_v,
            format!(
                "invalid Slice 2 notion_name `{}`: CoreV3Mac only certifies `EUF_CMA` or `UF_CMA`",
                cert.notion_name
            ),
        );
    }
    let assump_upper = cert.assumption_name.to_ascii_uppercase();
    if assump_upper != "PRF" && !assump_upper.starts_with("PRF(") {
        return CertCheckResultV3Mac::reject(
            computed_digest,
            cert.tag_bits,
            cert.q_t,
            cert.q_v,
            format!(
                "invalid Slice 2 assumption_name `{}`: CoreV3Mac only certifies `PRF` reductions",
                cert.assumption_name
            ),
        );
    }

    if !is_valid_blake3_hex(&cert.core_blake3) {
        return CertCheckResultV3Mac::reject(
            computed_digest,
            cert.tag_bits,
            cert.q_t,
            cert.q_v,
            format!("invalid core_blake3 hex digest: {:?}", cert.core_blake3),
        );
    }

    if cert.core_blake3 != computed_digest {
        return CertCheckResultV3Mac::reject(
            computed_digest.clone(),
            cert.tag_bits,
            cert.q_t,
            cert.q_v,
            format!(
                "core_blake3 digest mismatch: claimed {}, computed {}",
                cert.core_blake3, computed_digest
            ),
        );
    }

    if let Err(err) = validate_mac_expr_limits("tag_expr", &cert.tag_expr) {
        return CertCheckResultV3Mac::reject(computed_digest, cert.tag_bits, cert.q_t, cert.q_v, err);
    }
    if let Err(err) = validate_mac_expr_limits("verify_expr", &cert.verify_expr) {
        return CertCheckResultV3Mac::reject(computed_digest, cert.tag_bits, cert.q_t, cert.q_v, err);
    }

    if cert.tag_bits == 0 || cert.tag_bits > MAX_MAC_TAG_BITS {
        return CertCheckResultV3Mac::reject(
            computed_digest,
            cert.tag_bits,
            cert.q_t,
            cert.q_v,
            format!(
                "tag_bits {} must be in 1..={}",
                cert.tag_bits, MAX_MAC_TAG_BITS
            ),
        );
    }

    // Check 1 & 2 (exact mirror of `checkEufCmaCertV3`): key isolation & canonical PRF tag.
    if uses_key_outside_prf(&cert.tag_expr) {
        return CertCheckResultV3Mac::reject(
            computed_digest,
            cert.tag_bits,
            cert.q_t,
            cert.q_v,
            "Tag oracle leaks secret key `key` outside `prfEval(key, msg)`",
        );
    }

    if cert.tag_expr != canonical_prf_tag_expr() {
        return CertCheckResultV3Mac::reject(
            computed_digest,
            cert.tag_bits,
            cert.q_t,
            cert.q_v,
            format!(
                "tag_expr must be canonical PrfEval(Key, Msg), found {:?}",
                cert.tag_expr
            ),
        );
    }

    // Check 3: canonical PRF verification expression.
    if cert.verify_expr != canonical_prf_verify_expr() {
        return CertCheckResultV3Mac::reject(
            computed_digest,
            cert.tag_bits,
            cert.q_t,
            cert.q_v,
            format!(
                "verify_expr must be canonical EqTag(TagArg, PrfEval(Key, Msg)), found {:?}",
                cert.verify_expr
            ),
        );
    }

    // Check 4: forgery predicate must enforce `not (m in Q)`.
    if !cert.checks_fresh_msg {
        return CertCheckResultV3Mac::reject(
            computed_digest,
            cert.tag_bits,
            cert.q_t,
            cert.q_v,
            "EUF-CMA forgery check missing freshness guard `not (m in Q)` (`checks_fresh_msg = false`)",
        );
    }

    // Check 5: positive verification query count & arbitrary-precision rational bound parsing.
    if cert.q_v == 0 {
        return CertCheckResultV3Mac::reject(
            computed_digest,
            cert.tag_bits,
            cert.q_t,
            cert.q_v,
            "verification query count `q_v` must be >= 1",
        );
    }

    let num = match parse_decimal_biguint("claimed_guess_num", &cert.claimed_guess_num) {
        Ok(v) => v,
        Err(err) => {
            return CertCheckResultV3Mac::reject(
                computed_digest,
                cert.tag_bits,
                cert.q_t,
                cert.q_v,
                err,
            );
        }
    };
    let den = match parse_decimal_biguint("claimed_guess_den", &cert.claimed_guess_den) {
        Ok(v) => v,
        Err(err) => {
            return CertCheckResultV3Mac::reject(
                computed_digest,
                cert.tag_bits,
                cert.q_t,
                cert.q_v,
                err,
            );
        }
    };
    if den.is_zero() {
        return CertCheckResultV3Mac::reject(
            computed_digest,
            cert.tag_bits,
            cert.q_t,
            cert.q_v,
            "claimed_guess_den must be > 0",
        );
    }

    // Check 6: exact arbitrary-precision guessing bound:
    // `claimed_guess_num * 2^tag_bits >= claimed_guess_den * q_v`.
    let tag_space = BigUint::from(1u8) << (cert.tag_bits as usize);
    let lhs = &num * &tag_space;
    let rhs = &den * BigUint::from(cert.q_v);
    if lhs < rhs {
        return CertCheckResultV3Mac::reject(
            computed_digest,
            cert.tag_bits,
            cert.q_t,
            cert.q_v,
            format!(
                "claimed guessing bound {}/{} is smaller than required q_v / 2^tag_bits = {} / 2^{}",
                cert.claimed_guess_num, cert.claimed_guess_den, cert.q_v, cert.tag_bits
            ),
        );
    }

    CertCheckResultV3Mac::accept(computed_digest, cert.tag_bits, cert.q_t, cert.q_v)
}

/// Strictly parse (rejecting duplicate JSON keys, unknown fields, excessive depth/size,
/// and trailing garbage) and verify a `ProofCertificateV3Mac` JSON payload.
pub fn check_mac_cert_v3_json(json: &str) -> CertCheckResultV3Mac {
    let raw_digest = blake3::hash(json.as_bytes()).to_hex().to_string();

    if let Err(reason) = prescan_strict_json(json) {
        return CertCheckResultV3Mac::reject(
            raw_digest,
            0,
            0,
            0,
            format!("strict JSON prescan rejected payload: {}", reason),
        );
    }

    match serde_json::from_str::<ProofCertificateV3Mac>(json) {
        Ok(cert) => check_mac_cert_v3(&cert),
        Err(err) => CertCheckResultV3Mac::reject(
            raw_digest,
            0,
            0,
            0,
            format!("malformed ProofCertificateV3Mac JSON: {}", err),
        ),
    }
}

// ============================================================================
// 5. Small-Instance Finite EUF-CMA Executor (`eval_euf_cma_fin_rust`)
// ============================================================================

/// Built-in finite-instance MAC forgery adversary strategies (Spec 15 §3.5 / §4.2).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum MacFinAdvStrategy {
    /// Queries `Tag(0) -> t0` and submits fresh forgery `(1, t0)`.
    /// Achieves `1/T` on honest PRF-MAC and `1.0` on constant-tag MACs.
    GuessOrConstantForger,
    /// Queries `Tag(0)`. If the oracle leaks the secret key via `LeakPair(_, k)`,
    /// computes `prf(k, 1)` and forges `(1, prf(k, 1))` (probability `1.0`);
    /// otherwise falls back to guessing `(1, t0)` (probability `1/T` on honest PRF-MAC).
    KeyLeakForger,
    /// Queries `Tag(0) -> t0` and replays `(0, t0)`.
    /// Achieves `0` on honest EUF-CMA (`checks_fresh_msg = true`) and `1.0` when
    /// `not (m in Q)` is missing (`checks_fresh_msg = false`).
    ReplayForger,
    /// Queries `Tag(0)` and submits `q_v` distinct tag guesses `(1, 0), ..., (1, q_v - 1)`.
    /// Achieves `min(q_v, T) / T` on honest PRF-MAC.
    MultiVerifyGuessForger,
}

/// Concrete finite-instance adversary specification for `eval_euf_cma_fin_rust`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MacFinAdversary {
    pub name: String,
    pub q_t: usize,
    pub q_v: usize,
    pub strategy: MacFinAdvStrategy,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum MacFinVal {
    Nat(u64),
    Bool(bool),
    Pair(Box<MacFinVal>, Box<MacFinVal>),
    Err,
}

impl MacFinVal {
    fn as_nat(&self) -> Option<u64> {
        match self {
            MacFinVal::Nat(n) => Some(*n),
            MacFinVal::Pair(a, _) => a.as_nat(),
            _ => None,
        }
    }

    fn leaked_key(&self) -> Option<u64> {
        match self {
            MacFinVal::Pair(_, b) => b.as_nat(),
            _ => None,
        }
    }
}

/// Pairwise-independent finite PRF on `[0, T)` with key `k = k0 * T + k1 ∈ [0, T*T)`:
/// `prf(k, m) = (k0 + m * k1) % T`.
/// For every `T >= 1`, `(prf(k, 0), prf(k, 1)) = (k0, (k0 + k1) % T)` is a bijection
/// onto `[0, T) × [0, T)`, matching `finPrf16` in `Tests/CoreV3MacTest.lean`.
fn fin_prf_eval(tag_space: u64, key: u64, msg: u64) -> u64 {
    let k0 = key / tag_space;
    let k1 = key % tag_space;
    let t = tag_space as u128;
    let val = (k0 as u128 + (msg as u128) * (k1 as u128)) % t;
    val as u64
}

fn eval_mac_expr_fin(
    tag_space: u64,
    key: u64,
    msg: u64,
    tag_arg: u64,
    expr: &MacExpr,
) -> MacFinVal {
    match expr {
        MacExpr::Msg => MacFinVal::Nat(msg),
        MacExpr::Key => MacFinVal::Nat(key),
        MacExpr::TagArg => MacFinVal::Nat(tag_arg),
        MacExpr::ConstTag(c) => MacFinVal::Nat(*c % tag_space),
        MacExpr::PrfEval(ke, me) => match (
            eval_mac_expr_fin(tag_space, key, msg, tag_arg, ke),
            eval_mac_expr_fin(tag_space, key, msg, tag_arg, me),
        ) {
            (MacFinVal::Nat(kv), MacFinVal::Nat(mv)) => {
                MacFinVal::Nat(fin_prf_eval(tag_space, kv, mv))
            }
            _ => MacFinVal::Err,
        },
        MacExpr::LeakPair(a, b) => MacFinVal::Pair(
            Box::new(eval_mac_expr_fin(tag_space, key, msg, tag_arg, a)),
            Box::new(eval_mac_expr_fin(tag_space, key, msg, tag_arg, b)),
        ),
        MacExpr::EqTag(a, b) => match (
            eval_mac_expr_fin(tag_space, key, msg, tag_arg, a),
            eval_mac_expr_fin(tag_space, key, msg, tag_arg, b),
        ) {
            (MacFinVal::Nat(x), MacFinVal::Nat(y)) => MacFinVal::Bool(x == y),
            _ => MacFinVal::Err,
        },
        MacExpr::WrongMacOp(_) => MacFinVal::Err,
    }
}

/// Exact small-instance finite EUF-CMA executor over tag space `tag_space = T`.
///
/// Exhaustively sums over all `T * T` pairwise-independent keys `k = k0 * T + k1`,
/// runs the stateful Tag oracle with query log `Q`, and returns `(wins, total_outcomes)`:
/// - Honest PRF-MAC (`T = 16`, `q_v = 1`): `(16, 256)` = exact `1/16`
/// - Constant-tag MAC (`T = 16`): `(256, 256)` = exact `1.0`
/// - Key-leaking oracle (`T = 16`): `(256, 256)` = exact `1.0`
/// - Missing `not (m in Q)` replay (`T = 16`): `(256, 256)` = exact `1.0`
pub fn eval_euf_cma_fin_rust(
    tag_space: u64,
    scheme: &MacSchemeCore,
    adv: &MacFinAdversary,
) -> (u128, u128) {
    if tag_space == 0 || tag_space > 1_024 {
        return (0, 0);
    }
    let key_space = tag_space * tag_space;
    let mut wins: u128 = 0;

    for key in 0..key_space {
        let mut q_log: Vec<u64> = Vec::new();
        let mut last_resp = MacFinVal::Err;

        // Query phase: adversary queries `Tag(0)` when `q_t >= 1`.
        if adv.q_t >= 1 {
            let query_msg = 0u64;
            q_log.push(query_msg);
            last_resp = eval_mac_expr_fin(tag_space, key, query_msg, 0, &scheme.tag_expr);
        }

        // Forgery attempts phase (bounded by `adv.q_v`).
        let mut attempts: Vec<(u64, u64)> = Vec::new();
        match adv.strategy {
            MacFinAdvStrategy::GuessOrConstantForger => {
                let guessed_tag = last_resp.as_nat().unwrap_or(0) % tag_space;
                attempts.push((1, guessed_tag));
            }
            MacFinAdvStrategy::KeyLeakForger => {
                if let Some(leaked_k) = last_resp.leaked_key() {
                    let forged_tag = fin_prf_eval(tag_space, leaked_k, 1);
                    attempts.push((1, forged_tag));
                } else {
                    let guessed_tag = last_resp.as_nat().unwrap_or(0) % tag_space;
                    attempts.push((1, guessed_tag));
                }
            }
            MacFinAdvStrategy::ReplayForger => {
                let replayed_tag = last_resp.as_nat().unwrap_or(0) % tag_space;
                attempts.push((0, replayed_tag));
            }
            MacFinAdvStrategy::MultiVerifyGuessForger => {
                for i in 0..adv.q_v {
                    attempts.push((1, (i as u64) % tag_space));
                }
            }
        }
        attempts.truncate(adv.q_v);

        // Verification & freshness check.
        let mut forged = false;
        for (m, t) in attempts {
            let fresh_ok = if scheme.checks_fresh_msg {
                !q_log.contains(&m)
            } else {
                true
            };
            if fresh_ok
                && eval_mac_expr_fin(tag_space, key, m, t, &scheme.verify_expr)
                    == MacFinVal::Bool(true)
            {
                forged = true;
                break;
            }
        }
        if forged {
            wins += 1;
        }
    }

    (wins, key_space as u128)
}

// ============================================================================
// 6. Standalone Lean 4 V3 MAC Module Emitter (`emit_lean_v3_mac_module`)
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

fn emit_lean_mac_expr(expr: &MacExpr) -> String {
    match expr {
        MacExpr::Msg => ".msg".to_string(),
        MacExpr::Key => ".key".to_string(),
        MacExpr::TagArg => ".tagArg".to_string(),
        MacExpr::ConstTag(c) => format!("(.constTag {})", c),
        MacExpr::PrfEval(k, m) => {
            format!("(.prfEval {} {})", emit_lean_mac_expr(k), emit_lean_mac_expr(m))
        }
        MacExpr::LeakPair(a, b) => {
            format!("(.leakPair {} {})", emit_lean_mac_expr(a), emit_lean_mac_expr(b))
        }
        MacExpr::EqTag(a, b) => {
            format!("(.eqTag {} {})", emit_lean_mac_expr(a), emit_lean_mac_expr(b))
        }
        MacExpr::WrongMacOp(tag) => format!("(.wrongMacOp {})", lean_quote(tag)),
    }
}

/// Validate an unsigned ASCII decimal string for safe Lean `Nat` emission (`W1-P2-06`).
/// Returns `raw` verbatim iff non-empty, within `MAX_MAC_DECIMAL_DIGITS`, and all ASCII digits;
/// otherwise returns `"0"` so untrusted callers cannot inject Lean syntax.
fn sanitize_lean_decimal_nat(raw: &str) -> &str {
    if !raw.is_empty()
        && raw.len() <= MAX_MAC_DECIMAL_DIGITS
        && raw.bytes().all(|b| b.is_ascii_digit())
    {
        raw
    } else {
        "0"
    }
}

/// Emit a standalone Lean 4 module importing `ProofOven.Kernel.CoreV3Mac`, defining
/// `def cert : EufCmaCertV3`, proving `cert_valid` by `decide`, deriving
/// `security_theorem` via `checkEufCmaCertV3_sound`, and auditing `#print axioms`.
pub fn emit_lean_v3_mac_module(cert: &ProofCertificateV3Mac) -> String {
    let mut out = String::new();
    let theorem_name = crate::core_v3::sanitize_lean_block_comment_field(&cert.theorem_name);
    let scheme_name = crate::core_v3::sanitize_lean_block_comment_field(&cert.scheme_name);
    let notion_name = crate::core_v3::sanitize_lean_block_comment_field(&cert.notion_name);
    let assumption_name =
        crate::core_v3::sanitize_lean_block_comment_field(&cert.assumption_name);
    let reduction_name =
        crate::core_v3::sanitize_lean_block_comment_field(&cert.reduction_name);
    let core_blake3 = crate::core_v3::sanitize_lean_block_comment_field(&cert.core_blake3);
    let guess_num = sanitize_lean_decimal_nat(&cert.claimed_guess_num);
    let guess_den = sanitize_lean_decimal_nat(&cert.claimed_guess_den);
    out.push_str("/-\n");
    out.push_str("  Generated by proofoven-certcheck::core_v3_mac::emit_lean_v3_mac_module\n");
    out.push_str(&format!(
        "  Theorem: {} ({} is {} assuming {} via {})\n",
        theorem_name,
        scheme_name,
        notion_name,
        assumption_name,
        reduction_name
    ));
    out.push_str(&format!("  Core BLAKE3: {}\n", core_blake3));
    out.push_str(&format!(
        "  Parameters: tagBits = {}, qT = {}, qV = {}, bound = {}/{}\n",
        cert.tag_bits, cert.q_t, cert.q_v, guess_num, guess_den
    ));
    out.push_str("-/\n\n");
    out.push_str("import ProofOven.Kernel.CoreV3Mac\n\n");
    out.push_str("open ProofOven.Kernel.CoreV3\n");
    out.push_str("open ProofOven.Kernel.CoreV3Mac\n\n");
    out.push_str("def cert : EufCmaCertV3 := {\n");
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
        "  assumptionName := {},\n",
        lean_quote(&cert.assumption_name)
    ));
    out.push_str(&format!(
        "  reductionName := {},\n",
        lean_quote(&cert.reduction_name)
    ));
    out.push_str(&format!(
        "  tagExpr := {},\n",
        emit_lean_mac_expr(&cert.tag_expr)
    ));
    out.push_str(&format!(
        "  verifyExpr := {},\n",
        emit_lean_mac_expr(&cert.verify_expr)
    ));
    out.push_str(&format!(
        "  checksFreshMsg := {},\n",
        if cert.checks_fresh_msg { "true" } else { "false" }
    ));
    out.push_str(&format!("  tagBits := {},\n", cert.tag_bits));
    out.push_str(&format!("  qT := {},\n", cert.q_t));
    out.push_str(&format!("  qV := {},\n", cert.q_v));
    out.push_str(&format!("  claimedGuessNum := {},\n", guess_num));
    out.push_str(&format!("  claimedGuessDen := {},\n", guess_den));
    out.push_str(&format!(
        "  coreDigest := {}\n",
        lean_quote(&cert.core_blake3)
    ));
    out.push_str("}\n\n");
    out.push_str("theorem cert_valid : checkEufCmaCertV3 cert = true := by decide\n\n");
    out.push_str(
        "theorem security_theorem :\n  \
         (∀ (F : PrfFamily) (A : OracleForgeAdv F.D F.T),\n    \
           evalRealEufCma F cert.toScheme cert.qT cert.qV A =\n      \
             evalPrfRealComposed F cert.qT cert.qV A) ∧\n  \
         (∀ (D : Nat) (A : OracleForgeAdv D (2 ^ cert.tagBits)) (baseRf : Nat → Nat),\n    \
           evalIdealRfEufCma (2 ^ cert.tagBits) cert.qT cert.qV A baseRf * cert.claimedGuessDen ≤\n      \
             totalIdealRfOutcomes (2 ^ cert.tagBits) cert.qV A * cert.claimedGuessNum) ∧\n  \
         (∀ (tags : List Nat), tags.length ≤ cert.qV →\n    \
           sumR (2 ^ cert.tagBits) (fun y => ind (anyTagEq y tags)) * cert.claimedGuessDen ≤\n      \
             (2 ^ cert.tagBits) * cert.claimedGuessNum) :=\n  \
         checkEufCmaCertV3_sound cert cert_valid\n\n",
    );
    out.push_str("#print axioms security_theorem\n");
    out
}
