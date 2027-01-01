//! Targeted concrete-instance cryptanalysis: typed targets, verifier-owned
//! witnesses, dynamic epistemic horizons, and deterministic key selection.
//!
//! Mode B of `oven attack` operates on concrete artifacts (keys, moduli,
//! ciphertexts, nonces, S-box tables) rather than only auditing protocol specs.
//! Every emitted witness is produced only after an independent verifier
//! re-checks the recovered secret against the original target equations.

use crate::symmetric_trails::{analyze_sbox, SBoxReport};
use crate::witness::{
    make_witness_diagnostic, AccessModel, AttackGoal, AttackWitness, EpistemicHorizonReceipt,
    ATTACK_FOUND_VERDICT_LABEL, NO_ATTACK_VERDICT_LABEL,
};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict, Severity};
use proofoven_lattice::{
    babai_cvp, bellcore_fault_factor, bkz_reduce, boneh_durfee_factor_with_deadline, bsgs_mod_p,
    coppersmith_factor_roots, coppersmith_small_root, coppersmith_small_root_with_budget,
    cfrac_factor, ecm_factor, factor_from_crt_exponent, factor_from_private_exponent,
    franklin_reiter_related, hastad_crt_root_check, lll_reduce, pollard_pm1_factor,
    pollard_rho_factor, pollard_rho_mod_p, q_ary_image, roca_fingerprint,
    solve_hnp_lattice_with_block, squfof_factor, wiener_continued_fraction_check,
    williams_pp1_factor, HnpSample, RelatedMessageResult,
};
use proofoven_syntax::Span;
use serde::{Deserialize, Serialize};
use serde_json::Value as JsonValue;
use std::collections::{BTreeMap, BTreeSet};

// ---------------------------------------------------------------------------
// BigInt JSON helpers (strings only, supports decimal and 0x hex)
// ---------------------------------------------------------------------------

pub fn parse_bigint(raw: &str) -> Result<BigInt, String> {
    let t = raw.trim().replace('_', "");
    if t.is_empty() {
        return Err("empty bigint".to_string());
    }
    let (radix, digits) = if let Some(h) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        (16, h)
    } else if let Some(b) = t.strip_prefix("0b").or_else(|| t.strip_prefix("0B")) {
        (2, b)
    } else {
        (10, t.as_str())
    };
    BigInt::parse_bytes(digits.as_bytes(), radix)
        .ok_or_else(|| format!("invalid bigint `{raw}`"))
}

pub mod bigint_json {
    use super::parse_bigint;
    use num_bigint::BigInt;
    use serde::{Deserialize, Deserializer, Serializer};

    pub fn serialize<S>(v: &BigInt, s: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        s.serialize_str(&format!("0x{:x}", v))
    }

    pub fn deserialize<'de, D>(d: D) -> Result<BigInt, D::Error>
    where
        D: Deserializer<'de>,
    {
        let raw = String::deserialize(d)?;
        parse_bigint(&raw).map_err(serde::de::Error::custom)
    }
}

pub mod bigint_opt {
    use super::parse_bigint;
    use num_bigint::BigInt;
    use serde::{Deserialize, Deserializer, Serializer};

    pub fn serialize<S>(v: &Option<BigInt>, s: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        match v {
            Some(x) => s.serialize_some(&format!("0x{:x}", x)),
            None => s.serialize_none(),
        }
    }

    pub fn deserialize<'de, D>(d: D) -> Result<Option<BigInt>, D::Error>
    where
        D: Deserializer<'de>,
    {
        let raw = Option::<String>::deserialize(d)?;
        match raw {
            Some(s) => parse_bigint(&s).map(Some).map_err(serde::de::Error::custom),
            None => Ok(None),
        }
    }
}

pub mod bigint_vec {
    use super::parse_bigint;
    use num_bigint::BigInt;
    use serde::{Deserialize, Deserializer, Serializer};

    pub fn serialize<S>(v: &[BigInt], s: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        let out: Vec<String> = v.iter().map(|x| format!("0x{:x}", x)).collect();
        s.serialize_some(&out)
    }

    pub fn deserialize<'de, D>(d: D) -> Result<Vec<BigInt>, D::Error>
    where
        D: Deserializer<'de>,
    {
        let raw = Vec::<String>::deserialize(d)?;
        raw.iter()
            .map(|s| parse_bigint(s).map_err(serde::de::Error::custom))
            .collect()
    }
}

pub mod bigint_vec_vec {
    use super::parse_bigint;
    use num_bigint::BigInt;
    use serde::{Deserialize, Deserializer, Serializer};

    pub fn serialize<S>(v: &[Vec<BigInt>], s: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        let out: Vec<Vec<String>> = v
            .iter()
            .map(|row| row.iter().map(|x| format!("0x{:x}", x)).collect())
            .collect();
        s.serialize_some(&out)
    }

    pub fn deserialize<'de, D>(d: D) -> Result<Vec<Vec<BigInt>>, D::Error>
    where
        D: Deserializer<'de>,
    {
        let raw = Vec::<Vec<String>>::deserialize(d)?;
        raw.iter()
            .map(|row| {
                row.iter()
                    .map(|s| parse_bigint(s).map_err(serde::de::Error::custom))
                    .collect()
            })
            .collect()
    }
}

// ---------------------------------------------------------------------------
// Target model
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ConcreteTarget {
    RsaKey(RsaKeyTarget),
    RsaBroadcast(RsaBroadcastTarget),
    RsaCommonModulus(RsaCommonModulusTarget),
    RsaModuli(RsaModuliTarget),
    DiscreteLog(DiscreteLogTarget),
    EcdsaHnp(EcdsaHnpTarget),
    SmallLwe(SmallLweTarget),
    #[serde(rename = "custom_sbox", alias = "custom_s_box")]
    CustomSBox(CustomSBoxTarget),
}

impl ConcreteTarget {
    pub fn kind_name(&self) -> &'static str {
        match self {
            ConcreteTarget::RsaKey(_) => "rsa_key",
            ConcreteTarget::RsaBroadcast(_) => "rsa_broadcast",
            ConcreteTarget::RsaCommonModulus(_) => "rsa_common_modulus",
            ConcreteTarget::RsaModuli(_) => "rsa_moduli",
            ConcreteTarget::DiscreteLog(_) => "discrete_log",
            ConcreteTarget::EcdsaHnp(_) => "ecdsa_hnp",
            ConcreteTarget::SmallLwe(_) => "small_lwe",
            ConcreteTarget::CustomSBox(_) => "custom_sbox",
        }
    }

    pub fn label(&self) -> Option<&str> {
        match self {
            ConcreteTarget::RsaKey(t) => t.label.as_deref(),
            ConcreteTarget::RsaBroadcast(t) => t.label.as_deref(),
            ConcreteTarget::RsaCommonModulus(t) => t.label.as_deref(),
            ConcreteTarget::RsaModuli(t) => t.label.as_deref(),
            ConcreteTarget::DiscreteLog(t) => t.label.as_deref(),
            ConcreteTarget::EcdsaHnp(t) => t.label.as_deref(),
            ConcreteTarget::SmallLwe(t) => t.label.as_deref(),
            ConcreteTarget::CustomSBox(t) => t.label.as_deref(),
        }
    }

    pub fn target_name(&self, fallback: &str) -> String {
        self.label().unwrap_or(fallback).to_string()
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct PartialPrimeHint {
    /// Number of known bits (prefix or suffix width).
    pub bits: usize,
    #[serde(with = "bigint_json")]
    pub value: BigInt,
    /// Expected bit-length of the prime `p`; defaults to roughly `n.bits()/2`.
    #[serde(default)]
    pub p_bits: Option<usize>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct RsaKeyTarget {
    #[serde(default)]
    pub label: Option<String>,
    #[serde(with = "bigint_json")]
    pub n: BigInt,
    #[serde(with = "bigint_json")]
    pub e: BigInt,
    #[serde(default, with = "bigint_opt")]
    pub c: Option<BigInt>,
    // Optional private/CRT components for key-validation and selection.
    #[serde(default, with = "bigint_opt")]
    pub p: Option<BigInt>,
    #[serde(default, with = "bigint_opt")]
    pub q: Option<BigInt>,
    #[serde(default, with = "bigint_opt")]
    pub d: Option<BigInt>,
    #[serde(default, with = "bigint_opt")]
    pub dp: Option<BigInt>,
    #[serde(default, with = "bigint_opt")]
    pub dq: Option<BigInt>,
    #[serde(default, with = "bigint_opt")]
    pub qinv: Option<BigInt>,
    #[serde(default)]
    pub partial_p_msb: Option<PartialPrimeHint>,
    #[serde(default)]
    pub partial_p_lsb: Option<PartialPrimeHint>,
    // Partial private exponent / CRT exponent hints (`p_bits` carries total bit width).
    #[serde(default)]
    pub partial_d_msb: Option<PartialPrimeHint>,
    #[serde(default)]
    pub partial_d_lsb: Option<PartialPrimeHint>,
    #[serde(default)]
    pub partial_dp_msb: Option<PartialPrimeHint>,
    #[serde(default)]
    pub partial_dp_lsb: Option<PartialPrimeHint>,
    #[serde(default)]
    pub partial_dq_msb: Option<PartialPrimeHint>,
    #[serde(default)]
    pub partial_dq_lsb: Option<PartialPrimeHint>,
    /// Multi-prime RSA factor list (`n = prod(primes)`). Empty for ordinary 2-prime keys.
    #[serde(default, alias = "factors", with = "bigint_vec")]
    pub primes: Vec<BigInt>,
    // Fault / Bellcore material.
    #[serde(default, with = "bigint_opt")]
    pub faulty_signature: Option<BigInt>,
    #[serde(default, with = "bigint_opt")]
    pub signature: Option<BigInt>,
    #[serde(default, with = "bigint_opt")]
    pub message: Option<BigInt>,
    // Related ciphertext / padding / stereotyped plaintext fields.
    #[serde(default, with = "bigint_opt")]
    pub related_c: Option<BigInt>,
    #[serde(default, with = "bigint_opt")]
    pub related_delta: Option<BigInt>,
    #[serde(default)]
    pub pad_bits: Option<usize>,
    #[serde(default, with = "bigint_opt")]
    pub message_prefix: Option<BigInt>,
    #[serde(default)]
    pub message_prefix_shift: Option<usize>,
}

impl RsaKeyTarget {
    /// Convenience constructor used by tests/tooling.
    pub fn public(n: BigInt, e: BigInt) -> Self {
        Self {
            label: None,
            n,
            e,
            c: None,
            p: None,
            q: None,
            d: None,
            dp: None,
            dq: None,
            qinv: None,
            partial_p_msb: None,
            partial_p_lsb: None,
            partial_d_msb: None,
            partial_d_lsb: None,
            partial_dp_msb: None,
            partial_dp_lsb: None,
            partial_dq_msb: None,
            partial_dq_lsb: None,
            primes: Vec::new(),
            faulty_signature: None,
            signature: None,
            message: None,
            related_c: None,
            related_delta: None,
            pad_bits: None,
            message_prefix: None,
            message_prefix_shift: None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct RsaCongruence {
    #[serde(with = "bigint_json")]
    pub c: BigInt,
    #[serde(with = "bigint_json")]
    pub n: BigInt,
    /// Optional affine padding coefficient `a` in `c = (a*m + b)^e mod n` (default 1).
    #[serde(default, skip_serializing_if = "Option::is_none", with = "bigint_opt")]
    pub a: Option<BigInt>,
    /// Optional affine padding offset `b` in `c = (a*m + b)^e mod n` (default 0).
    #[serde(default, skip_serializing_if = "Option::is_none", with = "bigint_opt")]
    pub b: Option<BigInt>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct RsaBroadcastTarget {
    #[serde(default)]
    pub label: Option<String>,
    pub e: u32,
    pub pairs: Vec<RsaCongruence>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct RsaCommonModulusTarget {
    #[serde(default)]
    pub label: Option<String>,
    #[serde(with = "bigint_json")]
    pub n: BigInt,
    #[serde(with = "bigint_json")]
    pub c1: BigInt,
    #[serde(with = "bigint_json")]
    pub e1: BigInt,
    #[serde(with = "bigint_json")]
    pub c2: BigInt,
    #[serde(with = "bigint_json")]
    pub e2: BigInt,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct RsaModuliTarget {
    #[serde(default)]
    pub label: Option<String>,
    #[serde(with = "bigint_vec")]
    pub moduli: Vec<BigInt>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct DiscreteLogTarget {
    #[serde(default)]
    pub label: Option<String>,
    #[serde(with = "bigint_json")]
    pub g: BigInt,
    #[serde(with = "bigint_json")]
    pub h: BigInt,
    #[serde(with = "bigint_json")]
    pub p: BigInt,
    #[serde(default, with = "bigint_opt")]
    pub order: Option<BigInt>,
    #[serde(default)]
    pub order_bound: Option<u64>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct EcdsaSample {
    #[serde(with = "bigint_json")]
    pub r: BigInt,
    #[serde(with = "bigint_json")]
    pub s: BigInt,
    /// Signature hash / challenge scalar (`z` or `h`).
    #[serde(alias = "h")]
    #[serde(with = "bigint_json")]
    pub z: BigInt,
    /// Optional leaked prefix (MSB mode) or low bits (LSB mode); default 0.
    #[serde(default, with = "bigint_opt")]
    pub leaked_value: Option<BigInt>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct EcdsaPublicKey {
    /// Curve name understood by `proofoven-eval` (e.g. `P256`, `Ristretto255`).
    pub curve: String,
    /// Affine x coordinate (or scalar exponent for BLS12-381 targets).
    #[serde(default, with = "bigint_opt")]
    pub x: Option<BigInt>,
    #[serde(default, with = "bigint_opt")]
    pub y: Option<BigInt>,
    /// BLS12-381 exponent when `x`/`y` are omitted.
    #[serde(default, with = "bigint_opt")]
    pub exp: Option<BigInt>,
    #[serde(default)]
    pub inf: bool,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct EcdsaHnpTarget {
    #[serde(default)]
    pub label: Option<String>,
    #[serde(alias = "q", with = "bigint_json")]
    pub curve_order_q: BigInt,
    pub samples: Vec<EcdsaSample>,
    #[serde(default)]
    pub leaked_msb_bits: Option<usize>,
    #[serde(default)]
    pub leaked_lsb_bits: Option<usize>,
    #[serde(default)]
    pub public_key: Option<EcdsaPublicKey>,
    #[serde(default)]
    pub bkz_block_size: Option<usize>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct SmallLweTarget {
    #[serde(default)]
    pub label: Option<String>,
    #[serde(with = "bigint_vec_vec")]
    pub a: Vec<Vec<BigInt>>,
    #[serde(with = "bigint_vec")]
    pub b: Vec<BigInt>,
    #[serde(with = "bigint_json")]
    pub q: BigInt,
    #[serde(default, with = "bigint_opt")]
    pub error_bound: Option<BigInt>,
    #[serde(default, with = "bigint_opt")]
    pub secret_bound: Option<BigInt>,
    #[serde(default)]
    pub block_size: Option<usize>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CustomSBoxTarget {
    #[serde(default)]
    pub label: Option<String>,
    pub name: String,
    pub table: Vec<u8>,
    #[serde(default)]
    pub rounds: Option<usize>,
    #[serde(default)]
    pub branch_number: Option<usize>,
}

impl CustomSBoxTarget {
    pub fn label(&self) -> Option<&str> {
        self.label.as_deref().or(Some(self.name.as_str()))
    }
}

// ---------------------------------------------------------------------------
// Policy, budgets, reports
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AuditPolicy {
    pub min_rsa_bits: u32,
    pub min_ec_order_bits: u32,
    pub max_dlog_order_bits: u32,
    pub max_hnp_samples: usize,
    pub max_lwe_dim: usize,
    /// Explicit overrides for S-box weakness thresholds.
    pub sbox_max_ddt: Option<u32>,
    pub sbox_max_lat: Option<i32>,
    /// If a candidate supplies private/CRT components, require them consistent.
    pub require_private_key_consistency: bool,
}

impl Default for AuditPolicy {
    fn default() -> Self {
        Self {
            min_rsa_bits: 2048,
            min_ec_order_bits: 224,
            max_dlog_order_bits: 32,
            max_hnp_samples: 64,
            max_lwe_dim: 48,
            sbox_max_ddt: None,
            sbox_max_lat: None,
            require_private_key_consistency: true,
        }
    }
}

#[derive(Debug, Clone)]
pub struct AttackBudget {
    pub max_ops: u64,
    pub used_ops: u64,
    pub max_lattice_dim: usize,
}

impl Default for AttackBudget {
    fn default() -> Self {
        Self {
            max_ops: 40_000_000,
            used_ops: 0,
            max_lattice_dim: 48,
        }
    }
}

impl AttackBudget {
    pub fn remaining(&self) -> u64 {
        self.max_ops.saturating_sub(self.used_ops)
    }

    pub fn charge(&mut self, ops: u64) -> bool {
        if self.used_ops.saturating_add(ops) > self.max_ops {
            self.used_ops = self.max_ops;
            false
        } else {
            self.used_ops += ops;
            true
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum CheckStatus {
    Broken { attack_id: String },
    Passed,
    Warning { code: String },
    Skipped { reason: String },
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CheckResult {
    pub name: String,
    pub status: CheckStatus,
    pub detail: String,
}

impl CheckResult {
    fn passed(name: impl Into<String>, detail: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            status: CheckStatus::Passed,
            detail: detail.into(),
        }
    }

    fn skipped(name: impl Into<String>, reason: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            status: CheckStatus::Skipped {
                reason: reason.into(),
            },
            detail: String::new(),
        }
    }

    fn broken(name: impl Into<String>, attack_id: &str, detail: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            status: CheckStatus::Broken {
                attack_id: attack_id.to_string(),
            },
            detail: detail.into(),
        }
    }

    fn warning(name: impl Into<String>, code: &str, detail: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            status: CheckStatus::Warning {
                code: code.to_string(),
            },
            detail: detail.into(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TargetAuditReport {
    pub target_name: String,
    pub target_kind: String,
    pub checks: Vec<CheckResult>,
    pub witnesses: Vec<AttackWitness>,
    pub diagnostics: Vec<DiagnosticEnvelope>,
    pub horizon: EpistemicHorizonReceipt,
}

impl TargetAuditReport {
    pub fn has_broken(&self) -> bool {
        !self.witnesses.is_empty()
            || self.diagnostics.iter().any(|d| {
                d.severity == Severity::Error && d.verdict_impact == OvenVerdict::Burnt
            })
    }

    pub fn has_policy_warning(&self) -> bool {
        self.checks.iter().any(|c| {
            matches!(
                &c.status,
                CheckStatus::Warning { code }
                    if code.starts_with("W_KEY_") || code.starts_with("W_SYM_")
            )
        })
    }

    pub fn has_skipped(&self) -> bool {
        self.checks
            .iter()
            .any(|c| matches!(c.status, CheckStatus::Skipped { .. }))
    }

    pub fn verdict(&self) -> OvenVerdict {
        if self.has_broken() {
            OvenVerdict::Burnt
        } else if self.has_policy_warning() {
            OvenVerdict::BurntWeak
        } else if self.has_skipped() {
            OvenVerdict::Underbaked
        } else {
            OvenVerdict::Baked
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct KeySelectionReport {
    pub selected: Option<String>,
    pub selected_target_kind: Option<String>,
    pub eligible: Vec<String>,
    pub rejected: Vec<SelectionRejection>,
    pub rationale: String,
    pub recommendations: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct SelectionRejection {
    pub id: String,
    pub reasons: Vec<String>,
}

fn serialize_concrete_audit_verdict<S>(
    verdict: &OvenVerdict,
    serializer: S,
) -> Result<S::Ok, S::Error>
where
    S: serde::Serializer,
{
    match verdict {
        OvenVerdict::Baked => serializer.serialize_str("NoAttackFound"),
        other => other.serialize(serializer),
    }
}

fn deserialize_concrete_audit_verdict<'de, D>(deserializer: D) -> Result<OvenVerdict, D::Error>
where
    D: serde::Deserializer<'de>,
{
    let s = String::deserialize(deserializer)?;
    if s == "NoAttackFound" {
        return Ok(OvenVerdict::Baked);
    }
    OvenVerdict::deserialize(serde::de::value::StringDeserializer::<D::Error>::new(s))
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ConcreteAuditReport {
    #[serde(
        serialize_with = "serialize_concrete_audit_verdict",
        deserialize_with = "deserialize_concrete_audit_verdict"
    )]
    pub verdict: OvenVerdict,
    pub targets: Vec<TargetAuditReport>,
    pub witnesses: Vec<AttackWitness>,
    pub diagnostics: Vec<DiagnosticEnvelope>,
    pub horizon: EpistemicHorizonReceipt,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub selection: Option<KeySelectionReport>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct KeyCandidate {
    pub id: String,
    pub target: ConcreteTarget,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct SelectionPolicy {
    #[serde(flatten)]
    pub audit: AuditPolicy,
    /// Minimum estimated parameter security above the policy floor.
    #[serde(default)]
    pub require_parity: bool,
}

impl Default for SelectionPolicy {
    fn default() -> Self {
        Self {
            audit: AuditPolicy::default(),
            require_parity: false,
        }
    }
}

// ---------------------------------------------------------------------------
// Math helpers and independent verifiers
// ---------------------------------------------------------------------------

fn mod_norm(a: &BigInt, n: &BigInt) -> BigInt {
    let r = a % n;
    if r.is_negative() { r + n } else { r }
}

fn mod_inv(a: &BigInt, n: &BigInt) -> Option<BigInt> {
    let eg = mod_norm(a, n).extended_gcd(n);
    if eg.gcd.is_one() {
        Some(mod_norm(&eg.x, n))
    } else {
        None
    }
}

fn isqrt_big(n: &BigInt) -> Option<BigInt> {
    if n.is_negative() {
        return None;
    }
    if n.is_zero() {
        return Some(BigInt::zero());
    }
    let r = n.sqrt();
    if &r * &r == *n { Some(r) } else { None }
}

fn iroot_exact_big(val: &BigInt, e: u32) -> Option<BigInt> {
    if e == 0 || val.is_negative() {
        return None;
    }
    if val.is_zero() || e == 1 {
        return Some(val.clone());
    }
    let bits = val.bits() as usize;
    let hi_bits = (bits + e as usize - 1) / e as usize + 1;
    let mut lo = BigInt::zero();
    let mut hi = BigInt::one() << hi_bits;
    while lo <= hi {
        let mid = (&lo + &hi) >> 1usize;
        let p = mid.pow(e);
        if p == *val {
            return Some(mid);
        } else if p < *val {
            lo = mid + 1;
        } else {
            hi = mid - 1;
        }
    }
    None
}

fn is_small_prime_u32(n: u32) -> bool {
    if n < 2 {
        return false;
    }
    if n == 2 || n == 3 {
        return true;
    }
    if n % 2 == 0 || n % 3 == 0 {
        return false;
    }
    let mut i = 5u32;
    while i.saturating_mul(i) <= n {
        if n % i == 0 || n % (i + 2) == 0 {
            return false;
        }
        i += 6;
    }
    true
}

/// Detect whether `n = a^k` for any integer `a >= 2` and exponent `k >= 2`.
/// Checking only prime exponents `k <= n.bits()` is necessary and sufficient.
fn find_perfect_power(n: &BigInt) -> Option<(BigInt, u32)> {
    if *n < BigInt::from(4u32) {
        return None;
    }
    if let Some(root) = isqrt_big(n)
        && root > BigInt::one()
    {
        return Some((root, 2));
    }
    let max_k = n.bits() as u32;
    let mut k = 3u32;
    while k <= max_k {
        if is_small_prime_u32(k)
            && let Some(root) = iroot_exact_big(n, k)
            && root > BigInt::one()
        {
            return Some((root, k));
        }
        k += 2;
    }
    None
}

fn ceil_sqrt_u64(n: u64) -> u64 {
    if n == 0 {
        return 0;
    }
    let mut lo = 0u64;
    let mut hi = 1u64 << 32;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if mid.saturating_mul(mid) >= n {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    lo
}

fn bsgs_cost(order_bound: u64) -> u64 {
    ceil_sqrt_u64(order_bound)
        .saturating_mul(2)
        .saturating_add(1)
}

/// Deterministic Miller-Rabin probable-prime check (fixed bases; suitable for
/// key-validation warnings, not a proof of primality).
pub fn is_probable_prime(n: &BigInt) -> bool {
    if n < &BigInt::from(2) {
        return false;
    }
    let small = [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];
    for &p in &small {
        let bp = BigInt::from(p);
        if n == &bp {
            return true;
        }
        if (n % &bp).is_zero() {
            return false;
        }
    }
    let one = BigInt::one();
    let n_minus_1 = n - &one;
    let mut d = n_minus_1.clone();
    let mut s = 0u32;
    while d.is_even() {
        d >>= 1usize;
        s += 1;
    }
    for &a in &small {
        let a = BigInt::from(a);
        if &a >= n {
            continue;
        }
        let mut x = a.modpow(&d, n);
        if x == one || x == n_minus_1 {
            continue;
        }
        let mut composite = true;
        for _ in 1..s {
            x = (&x * &x) % n;
            if x == n_minus_1 {
                composite = false;
                break;
            }
        }
        if composite {
            return false;
        }
    }
    true
}

pub fn verify_rsa_factors(
    n: &BigInt,
    e: &BigInt,
    p: &BigInt,
    q: &BigInt,
    d: Option<&BigInt>,
) -> bool {
    if p <= &BigInt::one() || q <= &BigInt::one() || p * q != *n {
        return false;
    }
    if let Some(d) = d {
        let p1: BigInt = p - BigInt::one();
        let q1: BigInt = q - BigInt::one();
        let lcm = (&p1 / p1.gcd(&q1)) * &q1;
        if !((e * d - BigInt::one()) % lcm).is_zero() {
            return false;
        }
    }
    true
}

pub fn verify_dlog(g: &BigInt, h: &BigInt, p: &BigInt, x: &BigInt) -> bool {
    g.modpow(x, p) == mod_norm(h, p)
}

fn verify_lwe_candidate(
    target: &SmallLweTarget,
    s: &[BigInt],
    error_bound: &BigInt,
) -> bool {
    if s.len() != target.a.first().map_or(0, Vec::len) {
        return false;
    }
    if target.b.len() != target.a.len() {
        return false;
    }
    if let Some(sb) = &target.secret_bound {
        for x in s {
            if x.abs() > *sb {
                return false;
            }
        }
    }
    for (row, bi) in target.a.iter().zip(&target.b) {
        let mut acc = BigInt::zero();
        for (aij, sj) in row.iter().zip(s) {
            acc += aij * sj;
        }
        let e = mod_norm(&(bi - acc), &target.q);
        let centered = if e > (&target.q >> 1usize) { e - &target.q } else { e };
        if centered.abs() > *error_bound {
            return false;
        }
    }
    true
}

fn secp256k1_params() -> (BigInt, BigInt, BigInt, BigInt) {
    let p = parse_bigint("0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f")
        .expect("valid secp256k1 p");
    let q = parse_bigint("0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141")
        .expect("valid secp256k1 q");
    let gx = parse_bigint("0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798")
        .expect("valid secp256k1 gx");
    let gy = parse_bigint("0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8")
        .expect("valid secp256k1 gy");
    (p, q, gx, gy)
}

fn secp256k1_add(
    a: Option<(BigInt, BigInt)>,
    b: Option<(BigInt, BigInt)>,
    p: &BigInt,
) -> Option<(BigInt, BigInt)> {
    let Some((x1, y1)) = a else { return b };
    let Some((x2, y2)) = b else { return Some((x1, y1)) };
    if x1 == x2 {
        if mod_norm(&(&y1 + &y2), p).is_zero() {
            return None;
        }
        let num = mod_norm(&(BigInt::from(3u32) * &x1 * &x1), p);
        let den_inv = mod_inv(&(BigInt::from(2u32) * &y1), p)?;
        let m = mod_norm(&(num * den_inv), p);
        let x3 = mod_norm(&(&m * &m - &x1 - &x2), p);
        let y3 = mod_norm(&(&m * (&x1 - &x3) - &y1), p);
        Some((x3, y3))
    } else {
        let num = mod_norm(&(&y2 - &y1), p);
        let den_inv = mod_inv(&(&x2 - &x1), p)?;
        let m = mod_norm(&(num * den_inv), p);
        let x3 = mod_norm(&(&m * &m - &x1 - &x2), p);
        let y3 = mod_norm(&(&m * (&x1 - &x3) - &y1), p);
        Some((x3, y3))
    }
}

fn secp256k1_mul_g(k: &BigInt) -> Option<(BigInt, BigInt)> {
    let (p, q, gx, gy) = secp256k1_params();
    let mut scalar = mod_norm(k, &q);
    if scalar.is_zero() {
        return None;
    }
    let mut acc: Option<(BigInt, BigInt)> = None;
    let mut addend = Some((gx, gy));
    while !scalar.is_zero() {
        if scalar.is_odd() {
            acc = secp256k1_add(acc, addend.clone(), &p);
        }
        addend = secp256k1_add(addend.clone(), addend, &p);
        scalar >>= 1usize;
    }
    acc
}

fn known_ecdsa_curve_for_order(q: &BigInt) -> Option<&'static str> {
    use proofoven_eval::stdlib::crypto::ec_order_for_curve;
    if *q == ec_order_for_curve("P256") {
        return Some("P256");
    }
    if *q == ec_order_for_curve("P384") {
        return Some("P384");
    }
    if *q == secp256k1_params().1 {
        return Some("secp256k1");
    }
    None
}

fn ecdsa_point_matches_pk(pk: &EcdsaPublicKey, d: &BigInt) -> bool {
    if pk.curve.eq_ignore_ascii_case("secp256k1") {
        if pk.inf {
            return secp256k1_mul_g(d).is_none();
        }
        let (Some(px), Some(py)) = (&pk.x, &pk.y) else {
            return false;
        };
        let Some((lx, ly)) = secp256k1_mul_g(d) else {
            return false;
        };
        let (p, _, _, _) = secp256k1_params();
        return mod_norm(&lx, &p) == mod_norm(px, &p) && mod_norm(&ly, &p) == mod_norm(py, &p);
    }
    use proofoven_eval::stdlib::crypto::{curve_generator, ec_points_equal, ec_scalar_mul};
    use proofoven_eval::Value;
    let mut map = BTreeMap::new();
    map.insert("__type".to_string(), Value::Str("ECPoint".to_string()));
    map.insert("curve".to_string(), Value::Str(pk.curve.clone()));
    map.insert("inf".to_string(), Value::Bool(pk.inf));
    if let Some(x) = &pk.x {
        map.insert("x".to_string(), Value::BigInt(x.clone()));
    }
    if let Some(y) = &pk.y {
        map.insert("y".to_string(), Value::BigInt(y.clone()));
    }
    if let Some(exp) = &pk.exp {
        map.insert("exp".to_string(), Value::BigInt(exp.clone()));
    }
    let point_val = Value::Map(map);
    let generator = curve_generator(&pk.curve);
    let Ok(lhs) = ec_scalar_mul(&generator, d) else {
        return false;
    };
    ec_points_equal(&lhs, &point_val)
}

fn ecdsa_r_matches_nonce(curve: &str, q: &BigInt, k: &BigInt, r: &BigInt) -> bool {
    let k_norm = mod_norm(k, q);
    if k_norm.is_zero() {
        return false;
    }
    if curve == "secp256k1" {
        return secp256k1_mul_g(&k_norm).is_some_and(|(x, _)| mod_norm(&x, q) == mod_norm(r, q));
    }
    use proofoven_eval::stdlib::crypto::{curve_generator, ec_scalar_mul};
    use proofoven_eval::Value;
    let generator = curve_generator(curve);
    let Ok(Value::Map(m)) = ec_scalar_mul(&generator, &k_norm) else {
        return false;
    };
    if matches!(m.get("inf"), Some(Value::Bool(true))) {
        return false;
    }
    matches!(m.get("x"), Some(Value::BigInt(x)) if mod_norm(x, q) == mod_norm(r, q))
}

fn verify_ecdsa_hnp_candidate(
    target: &EcdsaHnpTarget,
    leak_mode: LeakMode,
    leaked_bits: usize,
    d: &BigInt,
) -> bool {
    let q = &target.curve_order_q;
    if d <= &BigInt::zero() || d >= q {
        return false;
    }
    let q_bits = q.bits() as usize;
    let two_l = BigInt::one() << leaked_bits;
    let mask = &two_l - BigInt::one();
    for smp in &target.samples {
        let Some(s_inv) = mod_inv(&smp.s, q) else {
            return false;
        };
        let k = mod_norm(&(&s_inv * (&smp.z + &smp.r * d)), q);
        if k.is_zero() {
            return false;
        }
        let leaked = smp.leaked_value.clone().unwrap_or_else(BigInt::zero);
        match leak_mode {
            LeakMode::Msb => {
                let shift = q_bits.saturating_sub(leaked_bits);
                if (&k >> shift) != leaked {
                    return false;
                }
            }
            LeakMode::Lsb => {
                if (&k & &mask) != mod_norm(&leaked, &two_l) {
                    return false;
                }
            }
        }
    }
    if let Some(pk) = &target.public_key
        && !ecdsa_point_matches_pk(pk, d)
    {
        return false;
    }
    true
}

#[inline]
fn is_well_formed_ecdsa_sample(s: &EcdsaSample, q: &BigInt) -> bool {
    s.r > BigInt::zero() && s.r < *q && s.s > BigInt::zero() && s.s < *q
}

/// Independent verifier for ECDSA nonce-reuse key recovery (supporting both
/// same-nonce `k_b = k_a` and BIP-62/RFC-6979 low-S negated `k_b = q - k_a`).
/// Requires the candidate pair `(cand_i, cand_j)` itself to be well-formed and
/// verified, while skipping unrelated malformed samples (`r` or `s` outside `(0, q)`
/// or non-invertible `s`). On known curves (`P256`, `P384`, `secp256k1`) verifies
/// `r == (k*G).x mod q` even when `public_key` is omitted.
fn verify_ecdsa_nonce_reuse_candidate(
    target: &EcdsaHnpTarget,
    cand_i: usize,
    cand_j: usize,
    d: &BigInt,
) -> Option<bool> {
    let q = &target.curve_order_q;
    if d <= &BigInt::zero() || d >= q {
        return None;
    }
    let ca = target.samples.get(cand_i)?;
    let cb = target.samples.get(cand_j)?;
    if ca.r != cb.r
        || !is_well_formed_ecdsa_sample(ca, q)
        || !is_well_formed_ecdsa_sample(cb, q)
    {
        return None;
    }
    let known_curve = known_ecdsa_curve_for_order(q);
    let mut matched_cand = false;
    let mut curve_verified = false;
    for i in 0..target.samples.len() {
        let a = &target.samples[i];
        if !is_well_formed_ecdsa_sample(a, q) {
            continue;
        }
        let Some(sa_inv) = mod_inv(&a.s, q) else {
            continue;
        };
        let ka = mod_norm(&(&sa_inv * (&a.z + &a.r * d)), q);
        if ka.is_zero() {
            if i == cand_i || i == cand_j {
                return None;
            }
            continue;
        }
        let neg_ka = mod_norm(&(-&ka), q);
        for (j, b) in target.samples.iter().enumerate().skip(i + 1) {
            if a.r != b.r {
                continue;
            }
            if !is_well_formed_ecdsa_sample(b, q) {
                if (i == cand_i && j == cand_j) || (i == cand_j && j == cand_i) {
                    return None;
                }
                continue;
            }
            let Some(sb_inv) = mod_inv(&b.s, q) else {
                if (i == cand_i && j == cand_j) || (i == cand_j && j == cand_i) {
                    return None;
                }
                continue;
            };
            let kb = mod_norm(&(&sb_inv * (&b.z + &b.r * d)), q);
            if kb != ka && kb != neg_ka {
                return None;
            }
            if let Some(curve) = known_curve {
                if !ecdsa_r_matches_nonce(curve, q, &ka, &a.r) {
                    return None;
                }
                curve_verified = true;
            }
            if (i == cand_i && j == cand_j) || (i == cand_j && j == cand_i) {
                matched_cand = true;
            }
        }
    }
    if !matched_cand {
        return None;
    }
    if let Some(pk) = &target.public_key {
        if !ecdsa_point_matches_pk(pk, d) {
            return None;
        }
        return Some(true);
    }
    Some(curve_verified)
}

/// Verified Schnorr nonce-reuse check (`s = ±k + z*d mod q` or `s = ±k - z*d mod q`,
/// covering BIP-340 even-Y nonce negation). Only accepts candidates independently
/// confirmed by `public_key` (`d*G == pk`) or a known curve nonce x-coordinate
/// (`(k*G).x mod q == r`).
fn verify_schnorr_nonce_reuse_candidate(
    target: &EcdsaHnpTarget,
    d: &BigInt,
    negate_challenge: bool,
) -> bool {
    let q = &target.curve_order_q;
    if d <= &BigInt::zero() || d >= q {
        return false;
    }
    let known_curve = known_ecdsa_curve_for_order(q);
    let mut verified_by_group = false;
    if let Some(pk) = &target.public_key {
        if !ecdsa_point_matches_pk(pk, d) {
            return false;
        }
        verified_by_group = true;
    }
    let mut matched_pair = false;
    for i in 0..target.samples.len() {
        let a = &target.samples[i];
        if a.r <= BigInt::zero() || a.r >= *q {
            continue;
        }
        let ka = if negate_challenge {
            mod_norm(&(&a.s + &a.z * d), q)
        } else {
            mod_norm(&(&a.s - &a.z * d), q)
        };
        let neg_ka = mod_norm(&(-&ka), q);
        for b in target.samples.iter().skip(i + 1) {
            if a.r != b.r {
                continue;
            }
            if ka.is_zero() {
                return false;
            }
            let kb = if negate_challenge {
                mod_norm(&(&b.s + &b.z * d), q)
            } else {
                mod_norm(&(&b.s - &b.z * d), q)
            };
            if kb != ka && kb != neg_ka {
                return false;
            }
            if target.public_key.is_none()
                && let Some(curve) = known_curve
            {
                // (-k*G).x == (k*G).x, so this check holds for both +k and -k.
                if !ecdsa_r_matches_nonce(curve, q, &ka, &a.r) {
                    return false;
                }
                verified_by_group = true;
            }
            matched_pair = true;
        }
    }
    matched_pair && verified_by_group
}

// ---------------------------------------------------------------------------
// Partial private-exponent (d MSB/LSB) bounded recovery
// ---------------------------------------------------------------------------

fn d_probe_matches(n: &BigInt, e: &BigInt, d: &BigInt) -> bool {
    if d <= &BigInt::zero() {
        return false;
    }
    let two = BigInt::from(2u32);
    if !n.gcd(&two).is_one() {
        return false;
    }
    two.modpow(e, n).modpow(d, n) == two
}

fn verify_recovered_private_d(
    n: &BigInt,
    e: &BigInt,
    d: &BigInt,
) -> Option<(BigInt, BigInt)> {
    let (p, q) = factor_from_private_exponent(n, e, d)?;
    if verify_rsa_factors(n, e, &p, &q, Some(d)) { Some((p, q)) } else { None }
}

fn try_partial_d_msb(
    n: &BigInt,
    e: &BigInt,
    hint: &PartialPrimeHint,
    budget: &mut AttackBudget,
    exhausted: &mut bool,
) -> Option<(BigInt, BigInt, BigInt)> {
    let total_bits = hint.p_bits.unwrap_or(n.bits() as usize);
    if hint.bits == 0 || hint.bits >= total_bits || total_bits > 4096 {
        return None;
    }
    let shift = total_bits - hint.bits;
    let base = &hint.value << shift;
    let range = BigInt::one() << shift;
    if base.is_zero() {
        return None;
    }
    // Fast exact scan for small unknown suffix widths (works identically for
    // both d = e^-1 mod phi(n) and FIPS/PKCS#1 d = e^-1 mod lcm(p-1, q-1)).
    if shift <= 20 {
        let upper_u64 = 1u64 << shift;
        let start = if base.is_even() { 1u64 } else { 0u64 };
        for x in (start..upper_u64).step_by(2) {
            if budget.remaining() == 0 {
                *exhausted = true;
                return None;
            }
            budget.used_ops += 1;
            let d = &base + BigInt::from(x);
            if d_probe_matches(n, e, &d)
                && let Some((p, q)) = verify_recovered_private_d(n, e, &d)
            {
                return Some((p, q, d));
            }
        }
        if e.is_even() {
            let even_start = if base.is_even() { 0u64 } else { 1u64 };
            for x in (even_start..upper_u64).step_by(2) {
                if budget.remaining() == 0 {
                    *exhausted = true;
                    return None;
                }
                budget.used_ops += 1;
                let d = &base + BigInt::from(x);
                if d_probe_matches(n, e, &d)
                    && let Some((p, q)) = verify_recovered_private_d(n, e, &d)
                {
                    return Some((p, q, d));
                }
            }
        }
        return None;
    }
    let center = ((e * &base - BigInt::one()) / n).to_u64().unwrap_or(0);
    let k_radius = 128u64;
    let upper = range;
    let mut visited: BTreeSet<u64> = BTreeSet::new();
    let mut k_candidates: Vec<u64> = Vec::new();
    let lo = center.saturating_sub(k_radius).max(1);
    let hi = center.saturating_add(k_radius);
    for k_u64 in lo..=hi {
        if visited.insert(k_u64) {
            k_candidates.push(k_u64);
        }
    }
    // Also cover lcm(p-1, q-1) = phi(n) / g where g = gcd(p-1, q-1) >= 2 is even.
    if let Some(e_u64) = e.to_u64()
        && e_u64 <= 65_537
    {
        for mult in (2u64..=64).step_by(2) {
            let c_m = center.saturating_mul(mult);
            for k_u64 in c_m.saturating_sub(16).max(1)..=c_m.saturating_add(16).min(e_u64) {
                if visited.insert(k_u64) {
                    k_candidates.push(k_u64);
                }
            }
        }
        for k_u64 in 1..e_u64 {
            if visited.insert(k_u64) {
                k_candidates.push(k_u64);
            }
        }
    } else {
        for mult in (2u64..=64).step_by(2) {
            let c_m = center.saturating_mul(mult);
            for k_u64 in c_m.saturating_sub(16).max(1)..=c_m.saturating_add(16) {
                if visited.insert(k_u64) {
                    k_candidates.push(k_u64);
                }
            }
        }
    }
    for k_u64 in k_candidates {
        let k = BigInt::from(k_u64);
        // d ≡ e^{-1} (mod k); if gcd(e,k) != 1 no solution exists.
        let Some(residue) = mod_inv(e, &k) else { continue };
        let base_mod_k = mod_norm(&base, &k);
        let x0 = mod_norm(&(&residue - &base_mod_k), &k);
        if x0 >= upper {
            continue;
        }
        let mut x = x0;
        while x < upper {
            if budget.remaining() == 0 {
                *exhausted = true;
                return None;
            }
            budget.used_ops += 1;
            let d = &base + &x;
            if d_probe_matches(n, e, &d)
                && let Some((p, q)) = verify_recovered_private_d(n, e, &d)
            {
                return Some((p, q, d));
            }
            x += &k;
        }
    }
    if budget.remaining() == 0 {
        *exhausted = true;
    }
    None
}

fn try_partial_d_lsb(
    n: &BigInt,
    e: &BigInt,
    hint: &PartialPrimeHint,
    budget: &mut AttackBudget,
    exhausted: &mut bool,
) -> Option<(BigInt, BigInt, BigInt)> {
    let total_bits = hint.p_bits.unwrap_or(n.bits() as usize);
    if hint.bits == 0 || hint.bits >= total_bits || total_bits > 4096 {
        return None;
    }
    // Only feasible when e is small enough to enumerate k in [1, e).
    let e_u64 = e.to_u64()?;
    if e_u64 > 65_537 {
        return None;
    }
    let two_l = BigInt::one() << hint.bits;
    let base = mod_norm(&hint.value, &two_l);
    let d_bound = BigInt::one() << total_bits.min(4096);
    for k_u64 in 1..e_u64 {
        if budget.remaining() == 0 {
            *exhausted = true;
            return None;
        }
        let k = BigInt::from(k_u64);
        let Some(residue) = mod_inv(e, &k) else { continue };
        // Solve d = base + 2^l * q ≡ residue (mod k).
        let g = two_l.gcd(&k);
        let diff = &residue - &base;
        if !(&diff % &g).is_zero() {
            continue;
        }
        let mod_k = &k / &g;
        if mod_k.is_zero() {
            continue;
        }
        let lhs = &two_l / &g;
        let rhs = &diff / &g;
        let Some(lhs_inv) = mod_inv(&lhs, &mod_k) else { continue };
        let q0 = mod_norm(&(&rhs * lhs_inv), &mod_k);
        let step = &two_l * &mod_k;
        let mut d = &base + &two_l * &q0;
        while d < d_bound {
            if budget.remaining() == 0 {
                *exhausted = true;
                return None;
            }
            budget.used_ops += 1;
            if d > BigInt::zero()
                && d_probe_matches(n, e, &d)
                && let Some((p, q)) = verify_recovered_private_d(n, e, &d)
            {
                return Some((p, q, d));
            }
            d += &step;
        }
    }
    if budget.remaining() == 0 {
        *exhausted = true;
    }
    None
}

// ---------------------------------------------------------------------------
// Witness + horizon helpers
// ---------------------------------------------------------------------------

fn build_witness(
    code: &str,
    attack_class: &str,
    target_name: &str,
    summary: &str,
    recovered_secret: String,
    trace_steps: Vec<String>,
    repairs: Vec<String>,
) -> AttackWitness {
    let diag = make_witness_diagnostic(
        code,
        OvenVerdict::Burnt,
        Span::default(),
        summary.to_string(),
        BurnCause::AttackWitness,
        code,
        &repairs,
    );
    let (goal, access_model) = match attack_class {
        "KeyRecovery" => (Some(AttackGoal::KeyRecovery), Some(AccessModel::CiphertextOnly)),
        "MessageRecovery" => (
            Some(AttackGoal::MessageRecovery),
            Some(AccessModel::CiphertextOnly),
        ),
        "Distinguisher" => (Some(AttackGoal::Distinguisher), Some(AccessModel::StaticAudit)),
        "Forgery" => (Some(AttackGoal::Forgery), Some(AccessModel::ActiveProtocol)),
        "KeyValidation" => (
            Some(AttackGoal::PolicyViolation),
            Some(AccessModel::StaticAudit),
        ),
        _ => (Some(AttackGoal::KeyRecovery), Some(AccessModel::CiphertextOnly)),
    };
    AttackWitness {
        attack_id: code.to_string(),
        attack_class: attack_class.to_string(),
        target_name: target_name.to_string(),
        summary: summary.to_string(),
        reexecuted_verified: true,
        trace_steps,
        recovered_secret: Some(recovered_secret),
        observed_advantage: None,
        claimed_bound: None,
        goal,
        access_model,
        queries: None,
        data_bytes: None,
        repair_recipe: repairs,
        diagnostic: diag,
    }
}

fn warning_diagnostic(code: &str, message: &str, repairs: &[String]) -> DiagnosticEnvelope {
    let mut d = DiagnosticEnvelope::warning(code, Span::default(), message.to_string());
    d.verdict_impact = OvenVerdict::BurntWeak;
    for r in repairs {
        d = d.with_repair(r.clone());
    }
    d
}

fn horizon_for(
    searched: Vec<String>,
    bounds: Vec<String>,
    unmodeled: Vec<String>,
    has_witness: bool,
) -> EpistemicHorizonReceipt {
    EpistemicHorizonReceipt {
        verdict_label: if has_witness {
            ATTACK_FOUND_VERDICT_LABEL.to_string()
        } else {
            NO_ATTACK_VERDICT_LABEL.to_string()
        },
        searched_attacks: searched,
        horizon_bounds: bounds.join("; "),
        unmodeled_classes: unmodeled,
    }
}

// ---------------------------------------------------------------------------
// RSA key + CRT validation + factoring / small-d / Coppersmith / GCD checks
// ---------------------------------------------------------------------------

fn rsa_repair() -> Vec<String> {
    vec![
        "Use RSA-3072+ (or RSA-2048 with a strict policy margin) generated with independent random primes and e = 65537".to_string(),
        "Never use small private exponents d < N^0.29 or shared primes across keys".to_string(),
    ]
}

#[allow(clippy::too_many_arguments)]
fn emit_crt_validation_result(
    name: &str,
    issues: Vec<String>,
    material: String,
    passed_detail: &str,
    policy: &AuditPolicy,
    checks: &mut Vec<CheckResult>,
    witnesses: &mut Vec<AttackWitness>,
    diagnostics: &mut Vec<DiagnosticEnvelope>,
) {
    if issues.is_empty() {
        checks.push(CheckResult::passed(
            "RSA CRT key consistency",
            passed_detail,
        ));
        return;
    }
    let issue_text = issues.join("; ");
    if policy.require_private_key_consistency {
        let summary =
            format!("RSA CRT key validation failed for target `{name}`: {issue_text}");
        let w = build_witness(
            "BRK-RSA-CRT",
            "KeyValidation",
            name,
            &summary,
            material,
            vec![
                format!("independently checked supplied RSA/CRT material: {issue_text}"),
                "rejected inconsistent private/CRT material before key acceptance".to_string(),
            ],
            rsa_repair(),
        );
        checks.push(CheckResult::broken(
            "RSA CRT key consistency",
            "BRK-RSA-CRT",
            &summary,
        ));
        witnesses.push(w);
    } else {
        let msg = format!(
            "RSA private/CRT material is inconsistent for `{name}`: {issue_text}"
        );
        checks.push(CheckResult::warning(
            "RSA CRT key consistency",
            "W_KEY_CRT_INCONSISTENT",
            &msg,
        ));
        diagnostics.push(warning_diagnostic(
            "W_KEY_CRT_INCONSISTENT",
            &msg,
            &rsa_repair(),
        ));
    }
}

fn rsa_crt_checks(
    t: &RsaKeyTarget,
    policy: &AuditPolicy,
    budget: &mut AttackBudget,
    owner_key_validation: bool,
    mut checks: &mut Vec<CheckResult>,
    mut witnesses: &mut Vec<AttackWitness>,
    diagnostics: &mut Vec<DiagnosticEnvelope>,
    mut searched: &mut Vec<String>,
    mut bounds: &mut Vec<String>,
) -> bool {
    let name = t.label.clone().unwrap_or_else(|| "rsa_key".to_string());
    if t.n <= BigInt::one() || t.e <= BigInt::one() || is_probable_prime(&t.n) {
        let (reason, evidence) = if t.n <= BigInt::one() {
            (
                format!("RSA modulus n={} is <= 1 (invalid RSA key)", t.n),
                "checked structural RSA validity invariants n > 1, composite(n), and e > 1"
                    .to_string(),
            )
        } else if t.e <= BigInt::one() {
            (
                format!(
                    "RSA public exponent e={} is <= 1 (degenerate/identity encryption)",
                    t.e
                ),
                "checked structural RSA validity invariants n > 1, composite(n), and e > 1"
                    .to_string(),
            )
        } else {
            (
                format!(
                    "RSA modulus n ({}-bit) is probable prime; private key d = e^-1 mod (n - 1) is trivially recoverable without factoring",
                    t.n.bits()
                ),
                "Miller-Rabin probable-prime check confirmed n is prime (an RSA modulus must be composite)"
                    .to_string(),
            )
        };
        let w = build_witness(
            "BRK-RSA-INVALID",
            "KeyValidation",
            &name,
            &reason,
            format!("n={}, e={}", t.n, t.e),
            vec![
                evidence,
                "rejected degenerate/prime/negative RSA parameters before ranking or acceptance"
                    .to_string(),
            ],
            rsa_repair(),
        );
        checks.push(CheckResult::broken("RSA structural sanity", "BRK-RSA-INVALID", &reason));
        witnesses.push(w);
        return false;
    }
    if let Some((base, exp)) = find_perfect_power(&t.n) {
        let reason = format!(
            "RSA modulus n ({}-bit) is a perfect power (base^{exp}); factorization is trivial via integer {exp}-th root",
            t.n.bits()
        );
        let w = build_witness(
            "BRK-RSA-INVALID",
            "KeyValidation",
            &name,
            &reason,
            format!("base=0x{:x}, exp={exp}", base),
            vec![
                format!("exact integer k-th root check found base^{exp} == n"),
                "rejected perfect-power RSA modulus before ranking or acceptance".to_string(),
            ],
            rsa_repair(),
        );
        checks.push(CheckResult::broken("RSA structural sanity", "BRK-RSA-INVALID", &reason));
        witnesses.push(w);
        return false;
    }
    let n_bits = t.n.bits();
    let policy_ok = n_bits >= policy.min_rsa_bits as u64;
    if policy_ok {
        checks.push(CheckResult::passed(
            "RSA modulus size policy",
            format!("{n_bits}-bit modulus >= {} bits", policy.min_rsa_bits),
        ));
    } else {
        let msg = format!(
            "RSA modulus is {n_bits} bits, below policy minimum {} bits",
            policy.min_rsa_bits
        );
        let repairs = vec![format!(
            "Generate a new RSA keypair with modulus >= {} bits",
            policy.min_rsa_bits
        )];
        checks.push(CheckResult::warning("RSA modulus size policy", "W_KEY_RSA_SMALL", &msg));
        diagnostics.push(warning_diagnostic("W_KEY_RSA_SMALL", &msg, &repairs));
    }

    if !t.e.is_odd() {
        let msg = "RSA public exponent e is even; typical RSA keys require odd e";
        checks.push(CheckResult::warning(
            "RSA public exponent parity",
            "W_KEY_RSA_EVEN_E",
            msg,
        ));
        diagnostics.push(warning_diagnostic(
            "W_KEY_RSA_EVEN_E",
            msg,
            &["Use e = 65537 (odd) and verify gcd(e, lcm(p-1,q-1)) = 1".to_string()],
        ));
    }

    let mut budget_skipped = false;
    let supplied_private = t.p.is_some()
        || t.q.is_some()
        || t.d.is_some()
        || t.dp.is_some()
        || t.dq.is_some()
        || t.qinv.is_some();

    let mut crt_consistent = true;
    if !t.primes.is_empty() {
        let k = t.primes.len();
        let mut crt_scope = vec!["product(primes)=n", "probable primality"];
        if t.d.is_some() {
            crt_scope.push("e*d mod lcm(p_i-1)");
        }
        if t.dp.is_some() {
            crt_scope.push("dp checks");
        }
        if t.dq.is_some() {
            crt_scope.push("dq checks");
        }
        if t.qinv.is_some() {
            crt_scope.push("qinv checks");
        }
        crt_scope.push("decryption probes");
        searched.push(format!(
            "RSA multi-prime CRT consistency ({} primes: {})",
            k,
            crt_scope.join(", ")
        ));
        let mut issues: Vec<String> = Vec::new();
        let mut material = String::new();
        if k < 2 {
            issues.push("multi-prime factor list requires at least 2 primes".to_string());
        }
        let mut product = BigInt::one();
        let mut first_two_prime = true;
        for (idx, p) in t.primes.iter().enumerate() {
            product *= p;
            if p <= &BigInt::one() {
                issues.push(format!("prime[{idx}] <= 1"));
                if idx < 2 {
                    first_two_prime = false;
                }
            } else if !is_probable_prime(p) {
                issues.push(format!("prime[{idx}] failed deterministic Miller-Rabin probable-prime check"));
                if idx < 2 {
                    first_two_prime = false;
                }
            }
            for prev in &t.primes[..idx] {
                if prev == p {
                    issues.push(format!("duplicate prime factor at index {idx}"));
                    break;
                }
            }
        }
        if product != t.n {
            issues.push("product(primes) == n failed".to_string());
        }
        let mut lcm = BigInt::one();
        for p in &t.primes {
            if p > &BigInt::one() {
                let pm1 = p - BigInt::one();
                lcm = (&lcm / lcm.gcd(&pm1)) * &pm1;
            }
        }
        if let Some(d) = &t.d {
            if d <= &BigInt::zero() {
                issues.push("private exponent d <= 0".to_string());
            } else if !((&t.e * d - BigInt::one()) % &lcm).is_zero() {
                issues.push("e*d == 1 mod lcm(p_i-1) failed".to_string());
            }
        }
        // Validate supplied PKCS#1 CRT fields (dp, dq, qinv) against primes[0] and primes[1].
        if k >= 2 && t.primes[0] > BigInt::one() && t.primes[1] > BigInt::one() {
            let p0 = &t.primes[0];
            let p1 = &t.primes[1];
            let p0_1 = p0 - BigInt::one();
            let p1_1 = p1 - BigInt::one();
            let expected_qinv = mod_inv(p1, p0);
            if let Some(qinv) = &t.qinv {
                match &expected_qinv {
                    Some(exp) if mod_norm(qinv, p0) == *exp => {}
                    Some(_) => issues.push("qinv != q^-1 mod p".to_string()),
                    None => issues.push("q is not invertible mod p".to_string()),
                }
            }
            if let Some(d) = &t.d {
                if let Some(dp) = &t.dp
                    && mod_norm(dp, &p0_1) != mod_norm(d, &p0_1)
                {
                    issues.push("dp != d mod (p-1)".to_string());
                }
                if let Some(dq) = &t.dq
                    && mod_norm(dq, &p1_1) != mod_norm(d, &p1_1)
                {
                    issues.push("dq != d mod (q-1)".to_string());
                }
            }
            if let Some(dp) = &t.dp {
                if dp <= &BigInt::zero() {
                    issues.push("dp <= 0".to_string());
                } else if p0_1 > BigInt::one() && !mod_norm(&(&t.e * dp), &p0_1).is_one() {
                    issues.push("e*dp == 1 mod (p-1) failed".to_string());
                }
            }
            if let Some(dq) = &t.dq {
                if dq <= &BigInt::zero() {
                    issues.push("dq <= 0".to_string());
                } else if p1_1 > BigInt::one() && !mod_norm(&(&t.e * dq), &p1_1).is_one() {
                    issues.push("e*dq == 1 mod (q-1) failed".to_string());
                }
            }
            if issues.is_empty() && first_two_prime {
                let dp_eff = t
                    .dp
                    .clone()
                    .or_else(|| t.d.as_ref().map(|d| mod_norm(d, &p0_1)));
                let dq_eff = t
                    .dq
                    .clone()
                    .or_else(|| t.d.as_ref().map(|d| mod_norm(d, &p1_1)));
                let qinv_eff = t.qinv.clone().or(expected_qinv);
                if (t.dp.is_some() || t.dq.is_some() || t.qinv.is_some())
                    && let (Some(dp), Some(dq), Some(qinv)) = (dp_eff, dq_eff, qinv_eff)
                {
                    let n01 = p0 * p1;
                    let mut probes: Vec<BigInt> =
                        [2u64, 3, 5, 7, 11, 13, 17].into_iter().map(BigInt::from).collect();
                    probes.push(std::cmp::min(p0, p1).clone() + BigInt::one());
                    probes.push((&n01 >> 1usize) + BigInt::from(7u64));
                    for raw_m in probes {
                        let m = mod_norm(&raw_m, &n01);
                        if m.is_zero() || (&m % p0).is_zero() || (&m % p1).is_zero() {
                            continue;
                        }
                        let c = m.modpow(&t.e, &n01);
                        let m1 = c.modpow(&dp, p0);
                        let m2 = c.modpow(&dq, p1);
                        let h = mod_norm(&((&m1 - &m2) * &qinv), p0);
                        let rec = &m2 + &h * p1;
                        if mod_norm(&rec, &n01) != m {
                            issues.push(format!(
                                "multi-prime CRT Garner recombination failed for probe m=0x{:x}",
                                m
                            ));
                            break;
                        }
                    }
                }
            }
        }
        if issues.is_empty() {
            let probe_d = t.d.clone().or_else(|| mod_inv(&t.e, &lcm));
            if probe_d.is_none() {
                issues.push("e is not invertible modulo lcm(p_i-1)".to_string());
            } else if let Some(d) = &probe_d {
                for msg in [2u64, 3, 5, 7, 11, 13, 17] {
                    let m = mod_norm(&BigInt::from(msg), &t.n);
                    if !m.gcd(&t.n).is_one() {
                        continue;
                    }
                    let c = m.modpow(&t.e, &t.n);
                    if c.modpow(d, &t.n) != m {
                        issues.push(format!(
                            "multi-prime decryption probe failed for m={msg}"
                        ));
                        break;
                    }
                }
            }
        }
        material.push_str(
            &t.primes
                .iter()
                .enumerate()
                .map(|(i, p)| format!("p{i}=0x{:x}", p))
                .collect::<Vec<_>>()
                .join(", "),
        );
        material.push_str(&format!(", issues={}", issues.join("; ")));
        let passed_detail = format!(
            "product of {k} probable primes == n, supplied e*d/dp/dq/qinv relations and decryption round-trips verified"
        );
        crt_consistent = issues.is_empty();
        emit_crt_validation_result(
            &name,
            issues,
            material,
            &passed_detail,
            policy,
            checks,
            witnesses,
            diagnostics,
        );
    } else if !supplied_private {
        checks.push(CheckResult::skipped(
            "RSA CRT key consistency",
            "no private/CRT components supplied (public-only audit)",
        ));
    } else {
        let p = t.p.clone().or_else(|| {
            t.q.as_ref().and_then(|q| {
                if !q.is_zero() && (&t.n % q).is_zero() {
                    Some(&t.n / q)
                } else {
                    None
                }
            })
        });
        let q = t.q.clone().or_else(|| {
            t.p.as_ref().and_then(|p| {
                if !p.is_zero() && (&t.n % p).is_zero() {
                    Some(&t.n / p)
                } else {
                    None
                }
            })
        });
        match (p, q) {
            (Some(p), Some(q)) => {
                let mut crt_scope = vec!["p*q=n", "probable primality"];
                if t.d.is_some() {
                    crt_scope.push("e*d mod lcm(p-1,q-1)");
                }
                if t.dp.is_some() {
                    crt_scope.push("dp checks");
                }
                if t.dq.is_some() {
                    crt_scope.push("dq checks");
                }
                if t.qinv.is_some() {
                    crt_scope.push("qinv checks");
                }
                if t.d.is_some() || (t.dp.is_some() && t.dq.is_some()) {
                    crt_scope.push("CRT decryption probes");
                }
                searched.push(format!("RSA CRT consistency ({})", crt_scope.join(", ")));
                let mut issues: Vec<String> = Vec::new();
                let mut probed_roundtrip = 0usize;
                if p <= BigInt::one() || q <= BigInt::one() || &p * &q != t.n {
                    issues.push("p*q == n failed or factor <= 1".to_string());
                } else {
                    if p == q {
                        issues.push("p == q (RSA modulus is a perfect square)".to_string());
                    }
                    let p_prime = is_probable_prime(&p);
                    let q_prime = is_probable_prime(&q);
                    if !p_prime {
                        issues.push("p failed deterministic Miller-Rabin probable-prime check".to_string());
                    }
                    if !q_prime {
                        issues.push("q failed deterministic Miller-Rabin probable-prime check".to_string());
                    }
                    let p1 = &p - BigInt::one();
                    let q1 = &q - BigInt::one();
                    let lcm = (&p1 / p1.gcd(&q1)) * &q1;
                    if !t.e.gcd(&lcm).is_one() {
                        issues.push("e is not invertible modulo lcm(p-1, q-1)".to_string());
                    }
                    if let Some(d) = &t.d {
                        if d <= &BigInt::zero() {
                            issues.push("private exponent d <= 0".to_string());
                        } else if !((&t.e * d - BigInt::one()) % &lcm).is_zero() {
                            issues.push("e*d == 1 mod lcm(p-1, q-1) failed".to_string());
                        }
                    }
                    let expected_qinv = mod_inv(&q, &p);
                    if let Some(qinv) = &t.qinv {
                        match &expected_qinv {
                            Some(exp) if mod_norm(qinv, &p) == *exp => {}
                            Some(_) => issues.push("qinv != q^-1 mod p".to_string()),
                            None => issues.push("q is not invertible mod p".to_string()),
                        }
                    }
                    if let Some(d) = &t.d {
                        if let Some(dp) = &t.dp
                            && mod_norm(dp, &p1) != mod_norm(d, &p1)
                        {
                            issues.push("dp != d mod (p-1)".to_string());
                        }
                        if let Some(dq) = &t.dq
                            && mod_norm(dq, &q1) != mod_norm(d, &q1)
                        {
                            issues.push("dq != d mod (q-1)".to_string());
                        }
                    }
                    if let Some(dp) = &t.dp {
                        if dp <= &BigInt::zero() {
                            issues.push("dp <= 0".to_string());
                        } else if p1 > BigInt::one() && !mod_norm(&(&t.e * dp), &p1).is_one() {
                            issues.push("e*dp == 1 mod (p-1) failed".to_string());
                        }
                    }
                    if let Some(dq) = &t.dq {
                        if dq <= &BigInt::zero() {
                            issues.push("dq <= 0".to_string());
                        } else if q1 > BigInt::one() && !mod_norm(&(&t.e * dq), &q1).is_one() {
                            issues.push("e*dq == 1 mod (q-1) failed".to_string());
                        }
                    }
                    if issues.is_empty() && p_prime && q_prime {
                        // Independent CRT decryption round-trip. Prefer supplied
                        // CRT exponents; otherwise derive them from d.
                        let dp_eff = t
                            .dp
                            .clone()
                            .or_else(|| t.d.as_ref().map(|d| mod_norm(d, &p1)));
                        let dq_eff = t
                            .dq
                            .clone()
                            .or_else(|| t.d.as_ref().map(|d| mod_norm(d, &q1)));
                        let qinv_eff = t.qinv.clone().or(expected_qinv);
                        if let (Some(dp), Some(dq), Some(qinv)) = (dp_eff, dq_eff, qinv_eff) {
                            let mut probes: Vec<BigInt> =
                                [2u64, 3, 5, 7, 11, 13, 17].into_iter().map(BigInt::from).collect();
                            // Always include probes > min(p, q) so m1 != m2 genuinely exercises Garner recombination.
                            probes.push(std::cmp::min(&p, &q).clone() + BigInt::one());
                            probes.push((&t.n >> 1usize) + BigInt::from(7u64));
                            for raw_m in probes {
                                let m = mod_norm(&raw_m, &t.n);
                                if m.is_zero() || (&m % &p).is_zero() || (&m % &q).is_zero() {
                                    continue;
                                }
                                let c = m.modpow(&t.e, &t.n);
                                let m1 = c.modpow(&dp, &p);
                                let m2 = c.modpow(&dq, &q);
                                // Standard Garner CRT recombination with qinv == q^-1 mod p.
                                let h = mod_norm(&((&m1 - &m2) * &qinv), &p);
                                let rec = &m2 + &h * &q;
                                if mod_norm(&rec, &t.n) != m {
                                    issues.push(format!(
                                        "CRT decryption round-trip failed for probe m=0x{:x}",
                                        m
                                    ));
                                    break;
                                }
                                probed_roundtrip += 1;
                            }
                        }
                    }
                }
                let passed_detail = if probed_roundtrip > 0 {
                    "p*q == n, p/q probable prime, supplied e*d/dp/dq/qinv relations consistent, CRT decryption round-trip verified"
                        .to_string()
                } else {
                    "p*q == n, p/q probable prime, supplied e*d/dp/dq/qinv relations consistent (no private exponent available for CRT decryption round-trip)"
                        .to_string()
                };
                let material = format!(
                    "p=0x{:x}, q=0x{:x}, issues={}",
                    p,
                    q,
                    issues.join("; ")
                );
                crt_consistent = issues.is_empty();
                emit_crt_validation_result(
                    &name,
                    issues,
                    material,
                    &passed_detail,
                    policy,
                    checks,
                    witnesses,
                    diagnostics,
                );
            }
            _ => {
                if t.p.is_some() || t.q.is_some() {
                    let mut issues = Vec::new();
                    let mut material_parts = Vec::new();
                    if let Some(p) = &t.p {
                        material_parts.push(format!("p=0x{:x}", p));
                        if p <= &BigInt::one() {
                            issues.push("supplied p <= 1".to_string());
                        } else if !(&t.n % p).is_zero() {
                            issues.push("supplied p does not divide n".to_string());
                        }
                    }
                    if let Some(q) = &t.q {
                        material_parts.push(format!("q=0x{:x}", q));
                        if q <= &BigInt::one() {
                            issues.push("supplied q <= 1".to_string());
                        } else if !(&t.n % q).is_zero() {
                            issues.push("supplied q does not divide n".to_string());
                        }
                    }
                    if issues.is_empty() {
                        issues.push(
                            "could not derive the complementary factor from supplied p/q material"
                                .to_string(),
                        );
                    }
                    searched.push(
                        "RSA CRT consistency (supplied p/q factor divisibility)".to_string(),
                    );
                    let material = format!(
                        "{}, issues={}",
                        material_parts.join(", "),
                        issues.join("; ")
                    );
                    crt_consistent = issues.is_empty();
                    emit_crt_validation_result(
                        &name,
                        issues,
                        material,
                        "",
                        policy,
                        checks,
                        witnesses,
                        diagnostics,
                    );
                } else if let Some(d) = &t.d {
                    searched.push(
                        "RSA private exponent e*d decryption probe round-trip (d-only material)"
                            .to_string(),
                    );
                    let mut issues = Vec::new();
                    if d <= &BigInt::zero() {
                        issues.push("private exponent d <= 0".to_string());
                    } else {
                        for msg in [2u64, 3, 5, 7, 11, 13, 17] {
                            let m = mod_norm(&BigInt::from(msg), &t.n);
                            if m.is_zero() {
                                continue;
                            }
                            let c = m.modpow(&t.e, &t.n);
                            if c.modpow(d, &t.n) != m {
                                issues.push(format!(
                                    "e*d decryption probe failed for m={msg}"
                                ));
                                break;
                            }
                        }
                    }
                    let extra = if t.dp.is_some() || t.dq.is_some() || t.qinv.is_some() {
                        "; dp/dq/qinv not verifiable without p/q"
                    } else {
                        ""
                    };
                    let passed_detail = format!(
                        "private exponent d passed e*d decryption probe round-trips{extra}"
                    );
                    let material = format!("d=0x{:x}, issues={}", d, issues.join("; "));
                    crt_consistent = issues.is_empty();
                    emit_crt_validation_result(
                        &name,
                        issues,
                        material,
                        &passed_detail,
                        policy,
                        checks,
                        witnesses,
                        diagnostics,
                    );
                } else {
                    let mut parts = Vec::new();
                    if t.dp.is_some() {
                        parts.push("dp");
                    }
                    if t.dq.is_some() {
                        parts.push("dq");
                    }
                    if t.qinv.is_some() {
                        parts.push("qinv");
                    }
                    checks.push(CheckResult::skipped(
                        "RSA CRT key consistency",
                        format!(
                            "{} supplied without p, q, or d; cannot validate CRT exponents without factors",
                            parts.join("/")
                        ),
                    ));
                }
            }
        }
    }

    // Trivial / small-factor checks.
    searched.push("RSA trivial factor / gcd(n,e) check".to_string());
    if t.n.is_even() {
        let p = BigInt::from(2u64);
        let q = &t.n / &p;
        if verify_rsa_factors(&t.n, &t.e, &p, &q, None) {
            let summary = format!("RSA modulus for target `{name}` is even and trivially factorable");
            let w = build_witness(
                "BRK-RSA-GCD",
                "KeyRecovery",
                &name,
                &summary,
                format!("p=0x{:x}, q=0x{:x}", p, q),
                vec!["checked p=2 divides n and p*q=n".to_string()],
                rsa_repair(),
            );
            checks.push(CheckResult::broken("RSA small factors", "BRK-RSA-GCD", &summary));
            witnesses.push(w);
        }
    }

    let g = t.n.gcd(&t.e);
    if g > BigInt::one() && g < t.n {
        let q = &t.n / &g;
        if verify_rsa_factors(&t.n, &t.e, &g, &q, None) {
            let summary = format!(
                "RSA public exponent shares factor with modulus for target `{name}`"
            );
            let w = build_witness(
                "BRK-RSA-GCD",
                "KeyRecovery",
                &name,
                &summary,
                format!("p=0x{:x}, q=0x{:x}", g, q),
                vec!["computed gcd(n, e) > 1 and verified p*q == n".to_string()],
                rsa_repair(),
            );
            checks.push(CheckResult::broken("RSA small factors", "BRK-RSA-GCD", &summary));
            witnesses.push(w);
        }
    }

    // Trial division for small factors (deterministically budget-charged).
    if budget.remaining() == 0 {
        budget_skipped = true;
        bounds.push("RSA trial division <= 200000 skipped: budget exhausted".to_string());
    } else {
        bounds.push("RSA trial division <= 200000".to_string());
        searched.push("RSA trial division <= 200000".to_string());
        let mut d = BigInt::from(3u64);
        let limit = BigInt::from(200_000u64);
        let mut found = None;
        let mut stopped_at_budget = false;
        while d < limit {
            if !budget.charge(1) {
                stopped_at_budget = true;
                break;
            }
            if (&t.n % &d).is_zero() {
                found = Some(d.clone());
                break;
            }
            d += 2u64;
        }
        if stopped_at_budget {
            budget_skipped = true;
            bounds.push(format!(
                "RSA trial division stopped at budget limit after divisors < 0x{:x}",
                d
            ));
        }
        if let Some(p) = found {
            let q = &t.n / &p;
            if verify_rsa_factors(&t.n, &t.e, &p, &q, None) {
                let summary = format!(
                    "RSA modulus for target `{name}` has a small factor recovered by trial division"
                );
                let w = build_witness(
                    "BRK-RSA-GCD",
                    "KeyRecovery",
                    &name,
                    &summary,
                    format!("p=0x{:x}, q=0x{:x}", p, q),
                    vec![format!("found small factor p=0x{:x} and verified p*q=n", p)],
                    rsa_repair(),
                );
                checks.push(CheckResult::broken("RSA small factors", "BRK-RSA-GCD", &summary));
                witnesses.push(w);
            }
        }
    }

    // Fermat close-prime check.
    if budget.remaining() == 0 {
        budget_skipped = true;
        bounds.push(
            "RSA Fermat close-prime <= 4096 iterations skipped: budget exhausted".to_string(),
        );
    } else {
        searched.push("RSA Fermat close-prime check (<= 4096 iterations)".to_string());
        let a0 = isqrt_big(&t.n).unwrap_or_else(|| t.n.sqrt() + 1);
        let mut a = a0;
        if &a * &a < t.n {
            a += 1;
        }
        let mut found = None;
        let mut iterations = 0usize;
        let mut stopped_at_budget = false;
        for _ in 0..4096 {
            if !budget.charge(1) {
                stopped_at_budget = true;
                break;
            }
            iterations += 1;
            let a2 = &a * &a;
            if let Some(b) = isqrt_big(&(a2 - &t.n)) {
                let p = &a - &b;
                let q = &a + &b;
                if p > BigInt::one() && q > BigInt::one() && &p * &q == t.n {
                    found = Some((p, q));
                    break;
                }
            }
            a += 1;
        }
        bounds.push(format!("RSA Fermat iterations searched = {iterations}"));
        if stopped_at_budget {
            budget_skipped = true;
            bounds.push("RSA Fermat close-prime check stopped at budget limit".to_string());
        }
        if let Some((p, q)) = found
            && verify_rsa_factors(&t.n, &t.e, &p, &q, None)
        {
            let summary = format!("RSA close primes for target `{name}` recovered by Fermat check");
            let w = build_witness(
                "BRK-RSA-GCD",
                "KeyRecovery",
                &name,
                &summary,
                format!("p=0x{:x}, q=0x{:x}", p, q),
                vec!["searched |p-q| via Fermat a^2 - n = b^2".to_string()],
                rsa_repair(),
            );
            checks.push(CheckResult::broken("RSA small factors", "BRK-RSA-GCD", &summary));
            witnesses.push(w);
        }
    }

    // Wiener small private exponent.
    if budget.remaining() == 0 {
        budget_skipped = true;
        bounds.push("RSA Wiener continued fractions skipped: budget exhausted".to_string());
    } else if !budget.charge((n_bits / 64).max(1)) {
        budget_skipped = true;
        bounds.push("RSA Wiener continued fractions skipped: budget exhausted".to_string());
    } else {
        searched.push(format!(
            "RSA Wiener continued fractions (d < (1/3) N^(1/4)) on {n_bits}-bit modulus"
        ));
        if let Some(w) = wiener_continued_fraction_check(&t.n, &t.e)
            && verify_rsa_factors(&t.n, &t.e, &w.p, &w.q, Some(&w.d))
        {
            let summary = format!(
                "RSA small private exponent recovered for target `{name}` via Wiener continued fractions"
            );
            let wit = build_witness(
                "BRK-RSA-WIENER",
                "KeyRecovery",
                &name,
                &summary,
                format!("p=0x{:x}, q=0x{:x}, d=0x{:x}", w.p, w.q, w.d),
                vec![
                    "expanded e/N continued fraction convergents k/d".to_string(),
                    "solved quadratic for p,q and verified p*q=n, e*d mod lcm(p-1,q-1)=1".to_string(),
                ],
                rsa_repair(),
            );
            checks.push(CheckResult::broken("RSA Wiener small-d", "BRK-RSA-WIENER", &summary));
            witnesses.push(wit);
        }
    }

    // Private-exponent / CRT-exponent leakage: recover factors directly.
    let try_supplied_secret_factor = |attack_code: &str,
                                         check_name: &str,
                                         summary: &str,
                                         steps: Vec<String>,
                                         pair: Option<(BigInt, BigInt)>,
                                         checks: &mut Vec<CheckResult>,
                                         witnesses: &mut Vec<AttackWitness>| {
        if let Some((p, q)) = pair
            && verify_rsa_factors(&t.n, &t.e, &p, &q, None)
            && !witnesses.iter().any(|w| w.attack_id == attack_code)
        {
            let w = build_witness(
                attack_code,
                "KeyRecovery",
                &name,
                summary,
                format!("p=0x{:x}, q=0x{:x}", p, q),
                steps,
                rsa_repair(),
            );
            checks.push(CheckResult::broken(check_name, attack_code, summary));
            witnesses.push(w);
        }
    };

    if owner_key_validation && crt_consistent && supplied_private {
        bounds.push(
            "RSA supplied private/CRT components validated for owner key consistency; leak-exploitation checks on full d/dp/dq skipped in key-selection mode"
                .to_string(),
        );
    } else {
        if let Some(d) = &t.d {
            if budget.remaining() == 0 || !budget.charge((n_bits / 64).max(4)) {
                budget_skipped = true;
                bounds.push("RSA factor recovery from supplied d skipped: budget exhausted".to_string());
            } else {
                searched.push("RSA factor recovery from supplied private exponent d (e*d-1 splitting)".to_string());
                let pair = factor_from_private_exponent(&t.n, &t.e, d);
                try_supplied_secret_factor(
                    "BRK-RSA-D-LEAK",
                    "RSA factor from private exponent",
                    &format!("RSA factors recovered for target `{name}` from supplied private exponent d"),
                    vec![
                        "used e*d - 1 = 2^s * r and Miller square-root-of-1 splitting with fixed bases".to_string(),
                        "verified recovered p*q == n".to_string(),
                    ],
                    pair,
                    &mut checks,
                    &mut witnesses,
                );
            }
        }
        if let Some(dp) = &t.dp {
            if budget.remaining() == 0 || !budget.charge((n_bits / 64).max(4)) {
                budget_skipped = true;
                bounds.push("RSA factor recovery from supplied dp skipped: budget exhausted".to_string());
            } else {
                searched.push("RSA factor recovery from supplied dp (gcd(a^(e*dp)-a, n))".to_string());
                let pair = factor_from_crt_exponent(&t.n, &t.e, dp);
                try_supplied_secret_factor(
                    "BRK-RSA-CRT-EXPONENT-LEAK",
                    "RSA factor from CRT exponent dp",
                    &format!("RSA factors recovered for target `{name}` from supplied dp"),
                    vec![
                        "computed gcd(a^(e*dp) - a, n) with fixed bases".to_string(),
                        "verified recovered p*q == n".to_string(),
                    ],
                    pair,
                    &mut checks,
                    &mut witnesses,
                );
            }
        }
        if let Some(dq) = &t.dq {
            if budget.remaining() == 0 || !budget.charge((n_bits / 64).max(4)) {
                budget_skipped = true;
                bounds.push("RSA factor recovery from supplied dq skipped: budget exhausted".to_string());
            } else {
                searched.push("RSA factor recovery from supplied dq (gcd(a^(e*dq)-a, n))".to_string());
                let pair = factor_from_crt_exponent(&t.n, &t.e, dq);
                try_supplied_secret_factor(
                    "BRK-RSA-CRT-EXPONENT-LEAK",
                    "RSA factor from CRT exponent dq",
                    &format!("RSA factors recovered for target `{name}` from supplied dq"),
                    vec![
                        "computed gcd(a^(e*dq) - a, n) with fixed bases".to_string(),
                        "verified recovered p*q == n".to_string(),
                    ],
                    pair,
                    &mut checks,
                    &mut witnesses,
                );
            }
        }
    }

    // Partial private exponent d (MSB or LSB hints).
    for (hint_opt, mode) in [
        (&t.partial_d_msb, "msb"),
        (&t.partial_d_lsb, "lsb"),
    ] {
        let Some(hint) = hint_opt else { continue };
        if budget.remaining() == 0 {
            budget_skipped = true;
            bounds.push(format!(
                "RSA partial-d ({mode}) bounded search skipped: budget exhausted"
            ));
            continue;
        }
        if !budget.charge(1000) {
            budget_skipped = true;
            bounds.push(format!(
                "RSA partial-d ({mode}) bounded search skipped: budget exhausted"
            ));
            continue;
        }
        if mode == "lsb" && t.e.to_u64().is_none_or(|v| v > 65_537) {
            bounds.push(
                "RSA partial-d (lsb) bounded k-enumeration skipped: e exceeds supported bound 65537"
                    .to_string(),
            );
            continue;
        }
        searched.push(format!(
            "RSA partial-d ({mode}) bounded modular-residue search over k < e"
        ));
        let mut exhausted = false;
        let found = if mode == "msb" {
            try_partial_d_msb(&t.n, &t.e, hint, budget, &mut exhausted)
        } else {
            try_partial_d_lsb(&t.n, &t.e, hint, budget, &mut exhausted)
        };
        if exhausted {
            budget_skipped = true;
            bounds.push(format!(
                "RSA partial-d ({mode}) search stopped at budget limit"
            ));
        }
        if let Some((p, q, d)) = found {
            let summary = format!(
                "RSA factors recovered for target `{name}` from partial d ({mode})"
            );
            let w = build_witness(
                "BRK-RSA-D-LEAK",
                "KeyRecovery",
                &name,
                &summary,
                format!("p=0x{:x}, q=0x{:x}, d=0x{:x}", p, q, d),
                vec![
                    format!("used partial-d {mode} hint and bounded k/d residue search"),
                    "verified RSA decryption probe and p*q == n".to_string(),
                ],
                rsa_repair(),
            );
            checks.push(CheckResult::broken(
                "RSA partial private exponent",
                "BRK-RSA-D-LEAK",
                &summary,
            ));
            witnesses.push(w);
        }
    }

    // Partial CRT-exponent (dp/dq) hints: small-e direct Coppersmith over k in [1, e).
    for (hint_opt, is_dq) in [
        (&t.partial_dp_msb, false),
        (&t.partial_dp_lsb, false),
        (&t.partial_dq_msb, true),
        (&t.partial_dq_lsb, true),
    ] {
        let Some(hint) = hint_opt else { continue };
        let label = if is_dq { "dq" } else { "dp" };
        let mode = if std::ptr::eq(hint_opt, if is_dq { &t.partial_dq_msb } else { &t.partial_dp_msb }) {
            "msb"
        } else {
            "lsb"
        };
        let e_u32 = u32::try_from(&t.e).ok();
        let Some(e_u32) = e_u32 else {
            bounds.push(format!("RSA partial-{label} Coppersmith skipped: e does not fit u32"));
            continue;
        };
        if !(2..=64).contains(&e_u32) {
            bounds.push(format!(
                "RSA partial-{label} Coppersmith skipped: small-e k-enumeration supports e <= 64 (got {e_u32})"
            ));
            continue;
        }
        let p_bits = hint.p_bits.unwrap_or((n_bits.div_ceil(2)) as usize);
        if hint.bits == 0 || hint.bits >= p_bits || p_bits > 4096 {
            checks.push(CheckResult::skipped(
                "RSA partial CRT exponent hint",
                format!("invalid {label} hint width {} for p_bits {}", hint.bits, p_bits),
            ));
            continue;
        }
        if budget.remaining() == 0 {
            budget_skipped = true;
            bounds.push(format!("RSA partial-{label} Coppersmith skipped: budget exhausted"));
            continue;
        }
        searched.push(format!(
            "RSA partial-{label} Coppersmith ({mode}, {e_u32}-way k enumeration)"
        ));
        let shift = p_bits - hint.bits;
        let base = if mode == "msb" {
            &hint.value << shift
        } else {
            hint.value.clone()
        };
        let scale = if mode == "msb" {
            BigInt::one()
        } else {
            BigInt::one() << hint.bits
        };
        let x_bound = if mode == "msb" {
            BigInt::one() << shift
        } else {
            BigInt::one() << shift
        };
        let denom = mod_norm(&(&t.e * &scale), &t.n);
        let Some(inv_denom) = mod_inv(&denom, &t.n) else {
            bounds.push(format!("RSA partial-{label} Coppersmith skipped: e*scale not invertible mod n"));
            continue;
        };
        let mut found_pair = None;
        for k in 1..u64::from(e_u32) {
            if !budget.charge(1000) {
                budget_skipped = true;
                bounds.push(format!("RSA partial-{label} Coppersmith stopped at budget limit (k={k})"));
                break;
            }
            let c0 = mod_norm(
                &((&t.e * &base - BigInt::one() + BigInt::from(k)) * &inv_denom),
                &t.n,
            );
            let coeffs = vec![c0, BigInt::one()];
            let mut roots = Vec::new();
            for (m, tt) in [(3usize, 3usize), (4, 4)] {
                let mut r = coppersmith_factor_roots(&t.n, &coeffs, &x_bound, m, tt);
                roots.append(&mut r);
                roots.sort();
                roots.dedup();
                if !roots.is_empty() {
                    break;
                }
            }
            for r in roots {
                let exp_candidate = &base + &scale * &r;
                if let Some((p, q)) = factor_from_crt_exponent(&t.n, &t.e, &exp_candidate)
                    && verify_rsa_factors(&t.n, &t.e, &p, &q, None)
                {
                    found_pair = Some((p, q));
                    break;
                }
            }
            if found_pair.is_some() {
                break;
            }
        }
        if let Some((p, q)) = found_pair {
            let summary = format!(
                "RSA factors recovered for target `{name}` from partial {label} via Coppersmith"
            );
            let w = build_witness(
                "BRK-RSA-CRT-EXPONENT-LEAK",
                "KeyRecovery",
                &name,
                &summary,
                format!("p=0x{:x}, q=0x{:x}", p, q),
                vec![
                    format!("enumerated CRT multiplier k in [1,{e_u32}) with {mode} {label} hint"),
                    "ran Coppersmith factor-root LLL and verified p*q == n".to_string(),
                ],
                rsa_repair(),
            );
            checks.push(CheckResult::broken(
                "RSA partial CRT exponent",
                "BRK-RSA-CRT-EXPONENT-LEAK",
                &summary,
            ));
            witnesses.push(w);
        }
    }

    // Bellcore/CRT fault attack on a faulty signature.
    if let Some(fs) = &t.faulty_signature {
        let msg = t.message.clone().or_else(|| {
            t.signature
                .as_ref()
                .map(|sig| sig.modpow(&t.e, &t.n))
        });
        if let Some(m) = msg {
            if budget.remaining() == 0 || !budget.charge((n_bits / 64).max(4)) {
                budget_skipped = true;
                bounds.push("RSA Bellcore fault attack skipped: budget exhausted".to_string());
            } else {
                searched.push("RSA Bellcore CRT fault attack (gcd(s_faulty^e - m, n))".to_string());
                let pair = bellcore_fault_factor(&t.n, &t.e, fs, &m);
                try_supplied_secret_factor(
                    "BRK-RSA-BELLCORE",
                    "RSA Bellcore CRT fault",
                    &format!("RSA factors recovered for target `{name}` via Bellcore CRT fault attack"),
                    vec![
                        "computed gcd(s_faulty^e - m, n)".to_string(),
                        "verified recovered factors multiply to n".to_string(),
                    ],
                    pair,
                    &mut checks,
                    &mut witnesses,
                );
            }
        } else {
            bounds.push("RSA Bellcore fault attack not attempted: faulty_signature supplied without message or valid signature".to_string());
        }
    }

    // Boneh-Durfee small private exponent (d < N^0.292) via Herrmann-May
    // unravelled linearization + adaptive high-precision LLL + exact resultant.
    let only_wiener_witness = !witnesses.is_empty()
        && witnesses.iter().all(|w| w.attack_id == "BRK-RSA-WIENER");
    // Since e*d = 1 + k*phi(N) > N/2 for k >= 1, d < N^0.292 requires e > N^0.708 / 2.
    let small_d_feasible =
        (t.e.bits() as f64) + 1.0 >= 0.68 * (n_bits as f64);
    if (witnesses.is_empty() || only_wiener_witness) && small_d_feasible {
        if budget.remaining() < 1000 {
            budget_skipped = true;
            bounds.push("RSA Boneh-Durfee small-d lattice skipped: budget exhausted".to_string());
        } else {
            let attempts = [
                (0.16f64, 2usize, 0usize),
                (0.18f64, 2usize, 0usize),
                (0.20f64, 2usize, 0usize),
                (0.22f64, 2usize, 0usize),
                (0.24f64, 2usize, 0usize),
                (0.26f64, 2usize, 0usize),
                (0.265f64, 5usize, 2usize),
                (0.27f64, 6usize, 2usize),
                (0.275f64, 7usize, 3usize),
                (0.28f64, 2usize, 0usize),
                (0.292f64, 2usize, 0usize),
                (0.292f64, 3usize, 1usize),
                (0.292f64, 4usize, 2usize),
            ];
            let bd_deadline =
                std::time::Instant::now() + std::time::Duration::from_millis(3500);
            let mut bd_found = None;
            let mut bd_attempted = false;
            let mut bd_high_m_skipped = false;
            for (delta, m, tt) in attempts {
                if m >= 6 && n_bits > 512 {
                    bd_high_m_skipped = true;
                    continue;
                }
                if std::time::Instant::now() >= bd_deadline {
                    budget_skipped = true;
                    bounds.push(
                        "RSA Boneh-Durfee small-d lattice stopped: wall-clock deadline reached"
                            .to_string(),
                    );
                    break;
                }
                if budget.remaining() < 1000 {
                    budget_skipped = true;
                    bounds.push(
                        "RSA Boneh-Durfee small-d lattice stopped: budget exhausted".to_string(),
                    );
                    break;
                }
                let mut ops = budget.remaining().min(10_000_000);
                let before = ops;
                let found = boneh_durfee_factor_with_deadline(
                    &t.n,
                    &t.e,
                    delta,
                    m,
                    tt,
                    &mut ops,
                    Some(bd_deadline),
                );
                budget.used_ops = budget.used_ops.saturating_add(before - ops);
                if !bd_attempted {
                    searched.push(format!(
                        "RSA Boneh-Durfee small-d Herrmann-May unravelled LLL + resultant (d < N^delta up to 0.292, m up to 7)"
                    ));
                    bd_attempted = true;
                }
                if let Some(w) = found {
                    bd_found = Some(w);
                    break;
                }
            }
            if bd_high_m_skipped {
                bounds.push(format!(
                    "RSA Boneh-Durfee m >= 6 skipped: modulus {n_bits} bits exceeds 512-bit cap for high-degree lattice reduction"
                ));
            }
            if let Some(w) = bd_found {
                if verify_rsa_factors(&t.n, &t.e, &w.p, &w.q, Some(&w.d)) {
                    let summary = format!(
                        "RSA small private exponent recovered for target `{name}` via Boneh-Durfee"
                    );
                    let wit = build_witness(
                        "BRK-RSA-BONEH-DURFEE",
                        "KeyRecovery",
                        &name,
                        &summary,
                        format!("p=0x{:x}, q=0x{:x}, d=0x{:x}", w.p, w.q, w.d),
                        vec![
                            "constructed Herrmann-May (u,x,y) shift lattice with unravelled relation x*y = u - 1".to_string(),
                            "reduced with high-precision LLL, extracted degree-1 relation or bivariate resultant root, and verified p*q=n and e*d mod lcm(p-1,q-1)=1".to_string(),
                        ],
                        rsa_repair(),
                    );
                    checks.push(CheckResult::broken(
                        "RSA Boneh-Durfee small-d",
                        "BRK-RSA-BONEH-DURFEE",
                        &summary,
                    ));
                    witnesses.push(wit);
                }
            }
        }
    } else if witnesses.is_empty() || only_wiener_witness {
        bounds.push(format!(
            "RSA Boneh-Durfee small-d skipped: e ({} bits) too small for d < N^0.292 on {n_bits}-bit modulus",
            t.e.bits()
        ));
    }

    // Deterministic CFRAC (continued-fraction factorization) for small/moderate moduli.
    if t.n.bits() > 96 {
        bounds.push(format!(
            "RSA CFRAC skipped: modulus {} bits exceeds deterministic factor-base cap 96 bits",
            t.n.bits()
        ));
    } else if witnesses.is_empty() {
        if budget.remaining() == 0 || !budget.charge(500) {
            budget_skipped = true;
            bounds.push("RSA CFRAC skipped: budget exhausted".to_string());
        } else {
            searched.push("RSA CFRAC continued-fraction smooth-relation search (factor base primes <= 2000)".to_string());
            let mut ops = budget.remaining().min(1_000_000);
            let before = ops;
            let pair = cfrac_factor(&t.n, &mut ops);
            budget.used_ops = budget.used_ops.saturating_add(before - ops);
            if let Some((p, q)) = pair
                && verify_rsa_factors(&t.n, &t.e, &p, &q, None)
            {
                let summary = format!("RSA factor recovered for target `{name}` via CFRAC");
                let w = build_witness(
                    "BRK-RSA-CFRAC",
                    "KeyRecovery",
                    &name,
                    &summary,
                    format!("p=0x{:x}, q=0x{:x}", p, q),
                    vec![
                        "collected smooth continued-fraction convergents and solved GF(2) parity dependency"
                            .to_string(),
                        "verified p*q == n".to_string(),
                    ],
                    rsa_repair(),
                );
                checks.push(CheckResult::broken("RSA CFRAC", "BRK-RSA-CFRAC", &summary));
                witnesses.push(w);
            }
        }
    }

    // SQUFOF for 64-bit moduli.
    if t.n.bits() > 64 {
        bounds.push("RSA SQUFOF skipped: modulus exceeds 64-bit domain".to_string());
    } else if witnesses.is_empty() {
        if budget.remaining() == 0 || !budget.charge(200) {
            budget_skipped = true;
            bounds.push("RSA SQUFOF skipped: budget exhausted".to_string());
        } else {
            searched.push("RSA SQUFOF (64-bit square forms factorization)".to_string());
            let mut ops = budget.remaining().min(1_000_000);
            let before = ops;
            let pair = squfof_factor(&t.n, &mut ops);
            budget.used_ops = budget.used_ops.saturating_add(before - ops);
            if let Some((p, q)) = pair
                && verify_rsa_factors(&t.n, &t.e, &p, &q, None)
            {
                let summary = format!("RSA factor recovered for target `{name}` via SQUFOF");
                let w = build_witness(
                    "BRK-RSA-SQUFOF",
                    "KeyRecovery",
                    &name,
                    &summary,
                    format!("p=0x{:x}, q=0x{:x}", p, q),
                    vec![
                        "ran deterministic Shanks SQUFOF continued-fraction square forms".to_string(),
                        "verified p*q == n".to_string(),
                    ],
                    rsa_repair(),
                );
                checks.push(CheckResult::broken("RSA SQUFOF", "BRK-RSA-SQUFOF", &summary));
                witnesses.push(w);
            }
        }
    }

    // Additional deterministic integer factoring methods: Pollard p-1, Williams
    // p+1, Pollard rho, SQUFOF-style Fermat continuation, and ECM.
    let factoring_cap_bits = 256u64;
    if t.n.bits() > factoring_cap_bits {
        let reason = format!(
            "modulus {} bits exceeds deterministic cap {} bits",
            t.n.bits(),
            factoring_cap_bits
        );
        bounds.push(format!(
            "RSA Pollard p-1/p+1/rho/ECM factoring skipped: {reason}"
        ));
        checks.push(CheckResult::skipped("RSA Pollard/ECM factoring", reason));
    } else if witnesses.is_empty() {
        let attempt_factor = |attack_code: &str,
                                  check_name: &str,
                                  summary: &str,
                                  steps: Vec<String>,
                                  cost: u64,
                                  f: &mut dyn FnMut(&mut u64) -> Option<(BigInt, BigInt)>,
                                  budget: &mut AttackBudget,
                                  budget_skipped: &mut bool,
                                  bounds: &mut Vec<String>,
                                  searched: &mut Vec<String>,
                                  checks: &mut Vec<CheckResult>,
                                  witnesses: &mut Vec<AttackWitness>| {
            if *budget_skipped
                || witnesses.iter().any(|w| w.attack_id == attack_code)
            {
                return;
            }
            if budget.remaining() == 0 || !budget.charge(cost) {
                *budget_skipped = true;
                bounds.push(format!("{check_name} skipped: budget exhausted"));
                return;
            }
            searched.push(check_name.to_string());
            let mut ops = budget.remaining().min(2_000_000);
            let before = ops;
            let pair = f(&mut ops);
            budget.used_ops = budget.used_ops.saturating_add(before - ops);
            if let Some((p, q)) = pair
                && verify_rsa_factors(&t.n, &t.e, &p, &q, None)
            {
                let w = build_witness(
                    attack_code,
                    "KeyRecovery",
                    &name,
                    summary,
                    format!("p=0x{:x}, q=0x{:x}", p, q),
                    steps,
                    rsa_repair(),
                );
                checks.push(CheckResult::broken(check_name, attack_code, summary));
                witnesses.push(w);
            }
        };

        attempt_factor(
            "BRK-RSA-POLLARD-PM1",
            "RSA Pollard p-1 factoring (B1=10000, B2=100000)",
            &format!("RSA factor recovered for target `{name}` via Pollard p-1"),
            vec!["computed stage-1/stage-2 exponent multiples and gcd(a^M - 1, n)".to_string(), "verified p*q == n".to_string()],
            10_000,
            &mut |ops| pollard_pm1_factor(&t.n, 10_000, 100_000, ops),
            budget,
            &mut budget_skipped,
            &mut bounds,
            &mut searched,
            &mut checks,
            &mut witnesses,
        );
        attempt_factor(
            "BRK-RSA-WILLIAMS-PP1",
            "RSA Williams p+1 factoring (B1=10000)",
            &format!("RSA factor recovered for target `{name}` via Williams p+1"),
            vec!["evaluated Lucas V_M(seed) mod n over primorial exponent and gcd(V-2, n)".to_string(), "verified p*q == n".to_string()],
            10_000,
            &mut |ops| williams_pp1_factor(&t.n, 10_000, ops),
            budget,
            &mut budget_skipped,
            &mut bounds,
            &mut searched,
            &mut checks,
            &mut witnesses,
        );
        attempt_factor(
            "BRK-RSA-POLLARD-RHO",
            "RSA Pollard rho factoring",
            &format!("RSA factor recovered for target `{name}` via Pollard rho"),
            vec!["ran deterministic Brent cycle detection with fixed seeds".to_string(), "verified p*q == n".to_string()],
            10_000,
            &mut |ops| {
                for seed in 1..=32u64 {
                    if *ops == 0 {
                        return None;
                    }
                    if let Some(pair) = pollard_rho_factor(&t.n, seed, ops) {
                        return Some(pair);
                    }
                }
                None
            },
            budget,
            &mut budget_skipped,
            &mut bounds,
            &mut searched,
            &mut checks,
            &mut witnesses,
        );
        attempt_factor(
            "BRK-RSA-ECM",
            "RSA Lenstra ECM factoring (B1=2000, 24 curves)",
            &format!("RSA factor recovered for target `{name}` via deterministic ECM"),
            vec!["evaluated Montgomery/Suyama curves over primitive stage-1 exponent".to_string(), "verified p*q == n".to_string()],
            20_000,
            &mut |ops| ecm_factor(&t.n, 2000, 24, ops),
            budget,
            &mut budget_skipped,
            &mut bounds,
            &mut searched,
            &mut checks,
            &mut witnesses,
        );
    }

    // ROCA/Infineon RSALib fingerprint (warning only; exact per-prime CRT across M_15,
    // microseconds runtime for all modulus sizes 512..4096+ bits).
    if budget.charge(1000) {
        searched.push("RSA ROCA/Infineon RSALib residue fingerprint".to_string());
        if roca_fingerprint(&t.n) {
            let msg = format!(
                "RSA modulus for `{name}` matches the ROCA/Infineon RSALib subgroup fingerprint (heuristic, not a proof)"
            );
            checks.push(CheckResult::warning(
                "RSA ROCA fingerprint",
                "W_KEY_ROCA_FINGERPRINT",
                &msg,
            ));
            diagnostics.push(warning_diagnostic(
                "W_KEY_ROCA_FINGERPRINT",
                &msg,
                &["Replace the key; Infineon RSALib-generated RSA keys are practically factorable (ROCA, CVE-2017-15361)".to_string()],
            ));
        }
    }

    // Partial prime bits via Howgrave-Graham/Coppersmith factor roots.
    if t.partial_p_msb.is_some() || t.partial_p_lsb.is_some() {
        let hints: Vec<(&str, &PartialPrimeHint)> = [
            t.partial_p_msb.as_ref().map(|h| ("msb", h)),
            t.partial_p_lsb.as_ref().map(|h| ("lsb", h)),
        ]
        .into_iter()
        .flatten()
        .collect();
        let mut coppersmith_found = false;
        let mut coppersmith_attempted = false;
        let mut coppersmith_budget_stop = false;
        for (mode, hint) in hints {
            if coppersmith_found {
                break;
            }
            if budget.remaining() == 0 {
                coppersmith_budget_stop = true;
                break;
            }
            let p_bits = hint.p_bits.unwrap_or((n_bits.div_ceil(2)) as usize);
            if hint.bits == 0 || hint.bits >= p_bits || p_bits > 4096 {
                checks.push(CheckResult::skipped(
                    "RSA Coppersmith partial p bits",
                    format!("invalid hint width {} for p_bits {}", hint.bits, p_bits),
                ));
                continue;
            }
            if !budget.charge(1000) {
                coppersmith_budget_stop = true;
                budget_skipped = true;
                break;
            }
            if !coppersmith_attempted {
                searched.push(
                    "RSA Coppersmith/Howgrave-Graham partial prime bits (MSB/LSB hints)"
                        .to_string(),
                );
                coppersmith_attempted = true;
            }
            let (coeffs, x_bound): (Vec<BigInt>, BigInt) = match mode {
                "msb" => {
                    let shift = p_bits - hint.bits;
                    let prefix = &hint.value << shift;
                    let x_bound = BigInt::one() << shift;
                    (vec![prefix, BigInt::one()], x_bound)
                }
                _ => {
                    let l = hint.bits;
                    let two_l = BigInt::one() << l;
                    let Some(inv) = mod_inv(&two_l, &t.n) else {
                        continue;
                    };
                    let c0 = mod_norm(&(&hint.value * inv), &t.n);
                    let x_bound = BigInt::one() << (p_bits - l);
                    (vec![c0, BigInt::one()], x_bound)
                }
            };
            let mut roots = Vec::new();
            for (m, tt) in [(3usize, 3usize), (4, 4), (5, 5)] {
                if budget.remaining() == 0 {
                    coppersmith_budget_stop = true;
                    budget_skipped = true;
                    break;
                }
                let mut r = coppersmith_factor_roots(&t.n, &coeffs, &x_bound, m, tt);
                roots.append(&mut r);
                roots.sort();
                roots.dedup();
                if !roots.is_empty() {
                    break;
                }
            }
            for r in roots {
                let candidate_p = match mode {
                    "msb" => {
                        let shift = p_bits - hint.bits;
                        (&hint.value << shift) + &r
                    }
                    _ => &hint.value + ((BigInt::one() << hint.bits) * &r),
                };
                if candidate_p > BigInt::one()
                    && candidate_p < t.n
                    && (&t.n % &candidate_p).is_zero()
                {
                    let candidate_q = &t.n / &candidate_p;
                    if verify_rsa_factors(&t.n, &t.e, &candidate_p, &candidate_q, None) {
                        let summary = format!(
                            "RSA factor recovered for target `{name}` from partial prime bits via Coppersmith"
                        );
                        let w = build_witness(
                            "BRK-RSA-COPPERSMITH",
                            "KeyRecovery",
                            &name,
                            &summary,
                            format!("p=0x{:x}, q=0x{:x}", candidate_p, candidate_q),
                            vec![
                                format!("built degree-1 monic polynomial from {} prime bits", mode),
                                "ran LLL on Howgrave-Graham lattice and verified p*q=n".to_string(),
                            ],
                            rsa_repair(),
                        );
                        checks.push(CheckResult::broken(
                            "RSA Coppersmith partial p bits",
                            "BRK-RSA-COPPERSMITH",
                            &summary,
                        ));
                        witnesses.push(w);
                        coppersmith_found = true;
                        break;
                    }
                }
            }
        }
        if coppersmith_budget_stop {
            budget_skipped = true;
            bounds.push(
                "RSA Coppersmith partial-prime-bit recovery skipped/stopped: budget exhausted"
                    .to_string(),
            );
        }
    }

    // Related-message (Franklin-Reiter) and stereotyped/short-pad message recovery.
    if let (Some(c), Some(c2), Some(delta)) = (&t.c, &t.related_c, &t.related_delta)
        && let Ok(e_u32) = u32::try_from(&t.e)
        && (2..=16).contains(&e_u32)
    {
        if budget.remaining() == 0 || !budget.charge(1000) {
            budget_skipped = true;
            bounds.push("RSA Franklin-Reiter related-message attack skipped: budget exhausted".to_string());
        } else {
            searched.push(format!("RSA Franklin-Reiter related-message attack (e={e_u32}, known delta)"));
            match franklin_reiter_related(&t.n, e_u32, c, c2, delta) {
                Some(RelatedMessageResult::Message(m)) => {
                    let summary = format!(
                        "RSA related-message plaintext recovered for target `{name}` via Franklin-Reiter"
                    );
                    let w = build_witness(
                        "BRK-RSA-FRANKLIN-REITER",
                        "MessageRecovery",
                        &name,
                        &summary,
                        format!("m=0x{:x}", m),
                        vec![
                            format!("built f(x)=x^{e_u32}-c1 and g(x)=(x+delta)^{e_u32}-c2"),
                            "computed polynomial gcd over Z_n[x] and verified both ciphertext equations".to_string(),
                        ],
                        vec!["Use randomized OAEP padding so related plaintexts do not share a polynomial relation".to_string()],
                    );
                    checks.push(CheckResult::broken("RSA Franklin-Reiter", "BRK-RSA-FRANKLIN-REITER", &summary));
                    witnesses.push(w);
                }
                Some(RelatedMessageResult::Factor(p, q)) if verify_rsa_factors(&t.n, &t.e, &p, &q, None) => {
                    let summary = format!(
                        "RSA factors recovered for target `{name}` during Franklin-Reiter polynomial gcd"
                    );
                    let w = build_witness(
                        "BRK-RSA-FRANKLIN-REITER",
                        "KeyRecovery",
                        &name,
                        &summary,
                        format!("p=0x{:x}, q=0x{:x}", p, q),
                        vec![
                            "leading coefficient inversion exposed a non-trivial factor of n".to_string(),
                            "verified p*q == n".to_string(),
                        ],
                        rsa_repair(),
                    );
                    checks.push(CheckResult::broken("RSA Franklin-Reiter", "BRK-RSA-FRANKLIN-REITER", &summary));
                    witnesses.push(w);
                }
                _ => {}
            }
        }
    }

    // Stereotyped/short-pad recovery: known plaintext prefix + unknown low bits.
    if let Some(c) = &t.c
        && let Ok(e_u32) = u32::try_from(&t.e)
        && (2..=11).contains(&e_u32)
    {
        let (prefix, unknown_bits) = if let (Some(pref), Some(shift)) =
            (&t.message_prefix, t.message_prefix_shift)
        {
            (pref.clone(), shift)
        } else if let Some(pad) = t.pad_bits {
            (BigInt::zero(), pad)
        } else {
            (BigInt::zero(), 0)
        };
        if unknown_bits > 0 && unknown_bits < n_bits as usize {
            if budget.remaining() == 0 || !budget.charge(1500) {
                budget_skipped = true;
                bounds.push("RSA stereotyped/short-pad Coppersmith attack skipped: budget exhausted".to_string());
            } else {
                searched.push(format!(
                    "RSA stereotyped/short-pad Coppersmith small-root (prefix, {unknown_bits} unknown bits, e={e_u32})"
                ));
                let mut coeffs = Vec::with_capacity(e_u32 as usize + 1);
                let mut binom = BigInt::one();
                for i in 0..=e_u32 as usize {
                    let coeff = &binom * prefix.pow((e_u32 as usize - i) as u32);
                    let coeff = if i == 0 { mod_norm(&(&coeff - c), &t.n) } else { mod_norm(&coeff, &t.n) };
                    coeffs.push(coeff);
                    if i < e_u32 as usize {
                        binom = binom * BigInt::from(e_u32 as usize - i) / BigInt::from(i + 1);
                    }
                }
                let x_bound = (BigInt::one() << unknown_bits) - BigInt::one();
                let mut roots = Vec::new();
                for m in [2usize, 3] {
                    let mut r = coppersmith_small_root(&t.n, &coeffs, &x_bound, m);
                    roots.append(&mut r);
                    roots.sort();
                    roots.dedup();
                    if !roots.is_empty() {
                        break;
                    }
                }
                let mut recovered_msg = None;
                for r in roots {
                    let m = &prefix + &r;
                    if m.modpow(&t.e, &t.n) == mod_norm(c, &t.n) {
                        recovered_msg = Some(m);
                        break;
                    }
                }
                if let Some(m) = recovered_msg {
                    let summary = format!(
                        "RSA stereotyped short-pad message recovered for target `{name}` via Coppersmith"
                    );
                    let w = build_witness(
                        "BRK-RSA-STEREOTYPED",
                        "MessageRecovery",
                        &name,
                        &summary,
                        format!("m=0x{:x}", m),
                        vec![
                            format!("built monic polynomial (prefix+x)^{e_u32}-c mod n with {unknown_bits} unknown bits"),
                            "ran Howgrave-Graham LLL small-root search and verified m^e == c (mod n)".to_string(),
                        ],
                        vec!["Use randomized OAEP padding; add full-width random padding to prevent stereotyped plaintext recovery".to_string()],
                    );
                    checks.push(CheckResult::broken("RSA stereo/short-pad", "BRK-RSA-STEREOTYPED", &summary));
                    witnesses.push(w);
                }
            }
        }
    }

    // Small ciphertext / unpadded plaintext e-th root check.
    if let Some(c) = &t.c
        && let Ok(e_u32) = u32::try_from(&t.e)
        && (2..=64).contains(&e_u32)
    {
        if budget.remaining() == 0 || !budget.charge((n_bits / 64).max(1)) {
            budget_skipped = true;
            bounds.push(
                "RSA unpadded small-message e-th root skipped: budget exhausted".to_string(),
            );
        } else {
            searched.push(format!("RSA unpadded small-message e-th root check (e={e_u32})"));
            if let Some(m) = iroot_exact_big(c, e_u32)
                && m.modpow(&t.e, &t.n) == mod_norm(c, &t.n)
            {
                let summary = format!(
                    "RSA ciphertext for target `{name}` was an unpadded exact {e_u32}-th power (small message)"
                );
                let w = build_witness(
                    "BRK-RSA-COPPERSMITH",
                    "MessageRecovery",
                    &name,
                    &summary,
                    format!("m=0x{:x}", m),
                    vec![
                        format!("computed exact integer {e_u32}-th root of c"),
                        "verified m^e == c (mod n)".to_string(),
                    ],
                    vec!["Use randomized OAEP/PSS padding; never encrypt unpadded short messages with small e".to_string()],
                );
                checks.push(CheckResult::broken(
                    "RSA unpadded small-message root",
                    "BRK-RSA-COPPERSMITH",
                    &summary,
                ));
                witnesses.push(w);
            }
        }
    }

    if witnesses.is_empty() && !budget_skipped {
        checks.push(CheckResult::passed(
            "RSA targeted attacks",
            "no break found within Wiener / Coppersmith / small-factor / CRT model",
        ));
    }
    budget_skipped
}

fn audit_rsa_key(
    t: &RsaKeyTarget,
    policy: &AuditPolicy,
    budget: &mut AttackBudget,
    fallback_name: &str,
    owner_key_validation: bool,
) -> TargetAuditReport {
    let target_name = t.label.clone().unwrap_or_else(|| fallback_name.to_string());
    let mut checks = Vec::new();
    let mut witnesses = Vec::new();
    let mut diagnostics = Vec::new();
    let mut searched = Vec::new();
    let mut bounds = Vec::new();
    let mut unmodeled = vec![
        "RSA partial-d bit exposure without a full supplied d (MSB/LSB partial-d lattice attacks)".to_string(),
        "Large-modulus NFS/QS factoring beyond deterministic ECM/Pollard budget caps".to_string(),
        "Side-channel/fault models beyond a single Bellcore CRT fault signature".to_string(),
    ];

    let budget_skipped = rsa_crt_checks(
        t,
        policy,
        budget,
        owner_key_validation,
        &mut checks,
        &mut witnesses,
        &mut diagnostics,
        &mut searched,
        &mut bounds,
    );

    if t.n.bits() <= 4096 {
        bounds.push(format!("RSA modulus bits = {}", t.n.bits()));
    }
    if budget_skipped {
        checks.push(CheckResult::skipped(
            "RSA targeted attacks",
            "one or more checks skipped: attack budget exhausted",
        ));
    }
    if t.partial_p_msb.is_none() && t.partial_p_lsb.is_none() {
        unmodeled.push("RSA Coppersmith partial-prime-bit recovery (no hint supplied)".to_string());
    }
    if t.c.is_none() {
        unmodeled.push("RSA stereotyped / short-padding message recovery (no ciphertext supplied)".to_string());
    } else if !u32::try_from(&t.e).is_ok_and(|e| (2..=64).contains(&e)) {
        unmodeled.push(
            "RSA unpadded small-message exact e-th root check (e outside supported 2..=64)"
                .to_string(),
        );
    }

    let has_witness = !witnesses.is_empty();
    let horizon = horizon_for(searched, bounds, unmodeled, has_witness);
    TargetAuditReport {
        target_name,
        target_kind: "rsa_key".to_string(),
        checks,
        witnesses,
        diagnostics,
        horizon,
    }
}


fn hastad_pair_plaintext_ok(m: &BigInt, e: u32, pair: &RsaCongruence) -> bool {
    let a = pair.a.clone().unwrap_or_else(BigInt::one);
    let b = pair.b.clone().unwrap_or_else(BigInt::zero);
    let x = mod_norm(&(&a * m + &b), &pair.n);
    x.modpow(&BigInt::from(e), &pair.n) == mod_norm(&pair.c, &pair.n)
}

/// Linear-padded Håstad broadcast via monic CRT polynomial + univariate Coppersmith.
/// Each congruence is `(a_i*m + b_i)^e == c_i (mod n_i)` with pairwise-coprime `n_i`.
fn hastad_linear_padded_root(
    e: u32,
    pairs: &[RsaCongruence],
    budget: &mut AttackBudget,
    bounds: &mut Vec<String>,
) -> Option<BigInt> {
    if e < 2 || e > 9 || pairs.len() < e as usize {
        return None;
    }
    let degree = e as usize;
    let mut polys: Vec<Vec<BigInt>> = Vec::with_capacity(pairs.len());
    for p in pairs {
        if p.n <= BigInt::one() {
            return None;
        }
        let n = &p.n;
        let a = mod_norm(&p.a.clone().unwrap_or_else(BigInt::one), n);
        let b = mod_norm(&p.b.clone().unwrap_or_else(BigInt::zero), n);
        if a.is_zero() {
            return None;
        }
        // (a*x + b)^e - c
        let mut coeffs = vec![BigInt::zero(); degree + 1];
        let mut binom = BigInt::one();
        let mut a_pow = BigInt::one();
        for j in 0..=degree {
            let b_pow = pow_big(&b, degree - j);
            coeffs[j] = mod_norm(&(&binom * &a_pow * &b_pow), n);
            if j == 0 {
                coeffs[j] = mod_norm(&(&coeffs[j] - &p.c), n);
            }
            if j < degree {
                binom = binom * BigInt::from(degree - j) / BigInt::from(j + 1);
                a_pow = (&a_pow * &a) % n;
            }
        }
        // Normalize to monic by multiplying by a^{-e}.
        let lead_inv = mod_inv(&coeffs[degree], n)?;
        for c in coeffs.iter_mut() {
            *c = mod_norm(&(&*c * &lead_inv), n);
        }
        polys.push(coeffs);
    }

    // CRT coefficient-wise to a monic polynomial modulo N = prod n_i.
    let mut combined = vec![BigInt::zero(); degree + 1];
    let mut modulus = BigInt::one();
    for (p, coeffs) in pairs.iter().zip(polys.iter()) {
        let n = &p.n;
        let inv = mod_inv(&modulus, n)?;
        for j in 0..=degree {
            let diff = mod_norm(&(&coeffs[j] - &combined[j]), n);
            let t = mod_norm(&(&diff * &inv), n);
            combined[j] += &t * &modulus;
        }
        modulus *= n;
        for c in combined.iter_mut() {
            *c = mod_norm(c, &modulus);
        }
    }
    let min_n = pairs.iter().map(|p| p.n.clone()).min()?;
    let max_x = &min_n - BigInt::one();
    let mod_bits = modulus.bits() as f64;
    let deadline = std::time::Instant::now() + std::time::Duration::from_millis(2500);
    for m in [2usize, 3, 4, 5] {
        if std::time::Instant::now() >= deadline {
            bounds.push(format!(
                "Håstad linear-padded Coppersmith stopped at m={m}: wall-clock deadline reached"
            ));
            break;
        }
        if budget.remaining() < 1000 {
            bounds.push(format!(
                "Håstad linear-padded Coppersmith stopped at m={m}: budget exhausted"
            ));
            break;
        }
        let t_shifts = (m * degree).min(6);
        let dim = m * degree + t_shifts;
        if dim > 48 {
            break;
        }
        // Howgrave-Graham / Coppersmith bound for `dim = m*d + t` shifts:
        // log2(X) < ((2*m*dim - d*m*(m+1)) / (dim*(dim-1))) * log2(N)
        let num = (2 * m * dim).saturating_sub(degree * m * (m + 1)) as f64;
        let den = (dim * (dim - 1)) as f64;
        let hg_exp = (num / den).max(0.0);
        let hg_bits = ((hg_exp * mod_bits).floor() as usize).saturating_sub(4);
        if hg_bits == 0 {
            continue;
        }
        let hg_bound = (BigInt::one() << hg_bits).saturating_sub_floor();
        let x_bound = if hg_bound < max_x { hg_bound } else { max_x.clone() };
        let mut ops = budget.remaining().min(500_000);
        let before = ops;
        let roots = coppersmith_small_root_with_budget(
            &modulus,
            &combined,
            &x_bound,
            m,
            20_000,
            &mut ops,
            Some(deadline),
        );
        budget.used_ops = budget.used_ops.saturating_add(before - ops);
        for root in roots {
            let cand = mod_norm(&root, &modulus);
            if pairs.iter().all(|p| hastad_pair_plaintext_ok(&cand, e, p)) {
                return Some(cand);
            }
            let neg = mod_norm(&(-&root), &modulus);
            if pairs.iter().all(|p| hastad_pair_plaintext_ok(&neg, e, p)) {
                return Some(neg);
            }
        }
    }
    None
}

trait SubOneFloor {
    fn saturating_sub_floor(self) -> BigInt;
}

impl SubOneFloor for BigInt {
    fn saturating_sub_floor(self) -> BigInt {
        if self > BigInt::one() {
            self - BigInt::one()
        } else {
            BigInt::one()
        }
    }
}

fn pow_big(base: &BigInt, exp: usize) -> BigInt {
    let mut acc = BigInt::one();
    for _ in 0..exp {
        acc *= base;
    }
    acc
}

fn audit_rsa_broadcast(t: &RsaBroadcastTarget, budget: &mut AttackBudget) -> TargetAuditReport {
    let target_name = t.label.clone().unwrap_or_else(|| "rsa_broadcast".to_string());
    let mut checks = Vec::new();
    let mut witnesses = Vec::new();
    let mut diagnostics = Vec::new();
    let mut searched: Vec<String> = Vec::new();
    let mut bounds = vec![format!("RSA broadcast e={}, pairs={}", t.e, t.pairs.len())];
    let unmodeled = vec![
        "RSA linearly-padded broadcast with e > 9 or non-affine/higher-degree padding".to_string(),
        "RSA broadcast with non-coprime moduli beyond pairwise GCD".to_string(),
    ];

    if t.pairs.iter().any(|p| p.n <= BigInt::one()) {
        let msg = "RSA broadcast contains invalid modulus n <= 1".to_string();
        checks.push(CheckResult::warning("RSA broadcast validation", "W_KEY_RSA_INVALID", &msg));
        diagnostics.push(warning_diagnostic("W_KEY_RSA_INVALID", &msg, &rsa_repair()));
    }

    // Pairwise GCD is independent of e and the Håstad pair-count threshold.
    if t.pairs.len() >= 2 {
        let gcd_cost = (t.pairs.len() as u64).saturating_mul(t.pairs.len() as u64);
        if !budget.charge(gcd_cost.max(1)) {
            bounds.push("RSA broadcast pairwise GCD skipped: budget exhausted".to_string());
            checks.push(CheckResult::skipped(
                "RSA broadcast pairwise GCD",
                "attack budget exhausted",
            ));
        } else {
            searched.push("RSA broadcast pairwise GCD".to_string());
            let mut gcd_hit = None;
            'outer: for i in 0..t.pairs.len() {
                if t.pairs[i].n <= BigInt::one() {
                    continue;
                }
                for j in (i + 1)..t.pairs.len() {
                    if t.pairs[j].n <= BigInt::one() {
                        continue;
                    }
                    let g = t.pairs[i].n.gcd(&t.pairs[j].n);
                    if g > BigInt::one() && g < t.pairs[i].n && g < t.pairs[j].n {
                        gcd_hit = Some((i, j, g));
                        break 'outer;
                    }
                }
            }
            if let Some((i, j, g)) = gcd_hit {
                let ni = &t.pairs[i].n;
                let qi = ni / &g;
                let nj = &t.pairs[j].n;
                let qj = nj / &g;
                if g > BigInt::one()
                    && qi > BigInt::one()
                    && qj > BigInt::one()
                    && &g * &qi == *ni
                    && &g * &qj == *nj
                {
                    let summary = format!(
                        "RSA broadcast moduli share a prime factor (target `{target_name}`)"
                    );
                    let w = build_witness(
                        "BRK-RSA-GCD",
                        "KeyRecovery",
                        &target_name,
                        &summary,
                        format!("shared_p=0x{:x}, q_i=0x{:x}, q_j=0x{:x}", g, qi, qj),
                        vec![
                            format!("computed gcd(n_{i}, n_{j}) > 1"),
                            format!("verified p*q_i=n_{i} and p*q_j=n_{j}"),
                        ],
                        rsa_repair(),
                    );
                    checks.push(CheckResult::broken(
                        "RSA broadcast pairwise GCD",
                        "BRK-RSA-GCD",
                        &summary,
                    ));
                    witnesses.push(w);
                }
            }
        }
    }

    // Deduplicate identical moduli and build a maximal pairwise-coprime subset
    // so redundant/duplicate entries never block Håstad broadcast recovery.
    let mut unique_pairs: Vec<RsaCongruence> = Vec::new();
    for pair in &t.pairs {
        if pair.n <= BigInt::one() {
            continue;
        }
        if unique_pairs.iter().all(|kept| kept.n.gcd(&pair.n).is_one()) {
            unique_pairs.push(pair.clone());
        }
    }

    if t.e < 2 {
        let msg = format!("RSA broadcast public exponent e={} is < 2 (invalid)", t.e);
        checks.push(CheckResult::warning("RSA Håstad broadcast", "W_KEY_RSA_INVALID", &msg));
        diagnostics.push(warning_diagnostic("W_KEY_RSA_INVALID", &msg, &rsa_repair()));
    } else if witnesses.is_empty() {
        if unique_pairs.len() < t.e as usize {
            checks.push(CheckResult::skipped(
                "RSA Håstad broadcast",
                format!(
                    "need >= {} pairs (pairwise-coprime distinct moduli) for e={}, got {}",
                    t.e,
                    t.e,
                    unique_pairs.len()
                ),
            ));
        } else {
            let hastad_cost = (unique_pairs.len() as u64)
                .saturating_mul(t.e as u64)
                .max(1);
            if !budget.charge(hastad_cost) {
                bounds.push("RSA Håstad broadcast skipped: budget exhausted".to_string());
                checks.push(CheckResult::skipped(
                    "RSA Håstad broadcast",
                    "attack budget exhausted",
                ));
            } else {
                searched.push(format!(
                    "RSA Håstad broadcast CRT + exact e-th root / linear-padded monic Coppersmith (e={})",
                    t.e
                ));
                let congruences: Vec<(BigInt, BigInt)> = unique_pairs
                    .iter()
                    .map(|p| (p.c.clone(), p.n.clone()))
                    .collect();
                let e_i = t.e;
                let exact_found = hastad_crt_root_check(e_i, &congruences)
                    .filter(|m| unique_pairs.iter().all(|p| hastad_pair_plaintext_ok(m, e_i, p)));
                let (found, via_linear) = if let Some(m) = exact_found {
                    (Some(m), false)
                } else {
                    let linear = hastad_linear_padded_root(e_i, &unique_pairs, budget, &mut bounds);
                    let via_linear = linear.is_some();
                    (linear, via_linear)
                };
                if let Some(m) = found
                    && unique_pairs.iter().all(|p| hastad_pair_plaintext_ok(&m, e_i, p))
                {
                    let all_ok = t.pairs.iter().filter(|p| p.n > BigInt::one()).all(|p| hastad_pair_plaintext_ok(&m, e_i, p));
                    let summary = if via_linear {
                        format!(
                            "RSA linearly-padded broadcast message recovered for target `{target_name}` via monic CRT Coppersmith"
                        )
                    } else {
                        format!(
                            "RSA broadcast message recovered for target `{target_name}` via CRT root extraction"
                        )
                    };
                    let steps = if via_linear {
                        vec![
                            format!(
                                "normalized (a_i*x+b_i)^{e_i}-c_i monic per modulus and combined coefficients via CRT"
                            ),
                            format!(
                                "ran univariate Coppersmith small-root search and verified {} coprime congruence(s) (all_pairs_match={all_ok})",
                                unique_pairs.len()
                            ),
                        ]
                    } else {
                        vec![
                            format!("combined {} coprime congruences with CRT (e={e_i})", unique_pairs.len()),
                            format!("verified (a_i*m+b_i)^e == c_i (mod n_i) for every coprime pair (all_pairs_match={all_ok})"),
                        ]
                    };
                    let w = build_witness(
                        "BRK-RSA-HASTAD",
                        "MessageRecovery",
                        &target_name,
                        &summary,
                        format!("m=0x{:x}", m),
                        steps,
                        vec!["Use randomized OAEP padding and avoid broadcasting related plaintexts under low e to >= e recipients".to_string()],
                    );
                    checks.push(CheckResult::broken("RSA Håstad broadcast", "BRK-RSA-HASTAD", &summary));
                    witnesses.push(w);
                } else {
                    checks.push(CheckResult::passed(
                        "RSA Håstad broadcast",
                        "CRT root / linear-padded Coppersmith search found no exact small plaintext",
                    ));
                    bounds.push(
                        "Håstad CRT exact-root and linear-padded Coppersmith checks completed without an exact small plaintext"
                            .to_string(),
                    );
                }
            }
        }
    } else {
        bounds.push(
            "Håstad broadcast not attempted: pairwise GCD already recovered shared factors"
                .to_string(),
        );
    }
    bounds.push(format!("budget used {}", budget.used_ops));
    let has_witness = !witnesses.is_empty();
    TargetAuditReport {
        target_name,
        target_kind: "rsa_broadcast".to_string(),
        checks,
        witnesses,
        diagnostics,
        horizon: horizon_for(searched, bounds, unmodeled, has_witness),
    }
}



fn modpow_signed(base: &BigInt, exp: &BigInt, n: &BigInt) -> Option<BigInt> {
    let b = mod_norm(base, n);
    if exp >= &BigInt::zero() {
        Some(b.modpow(exp, n))
    } else {
        let inv = mod_inv(&b, n)?;
        Some(inv.modpow(&(-exp), n))
    }
}

fn audit_common_modulus(
    t: &RsaCommonModulusTarget,
    budget: &mut AttackBudget,
) -> TargetAuditReport {
    let target_name = t.label.clone().unwrap_or_else(|| "rsa_common_modulus".to_string());
    let mut checks = Vec::new();
    let mut witnesses = Vec::new();
    let mut diagnostics = Vec::new();
    let mut searched = Vec::new();
    let mut bounds = vec![format!(
        "RSA common-modulus e1={} bits, e2={} bits, n={} bits",
        t.e1.bits(),
        t.e2.bits(),
        t.n.bits()
    )];
    let unmodeled = vec![
        "Common-modulus with non-coprime exponents where m^gcd(e1,e2) is not a small exact root"
            .to_string(),
        "Additional side information / related-message variants beyond two congruences".to_string(),
    ];

    if t.n <= BigInt::one() || t.e1 <= BigInt::one() || t.e2 <= BigInt::one() {
        let msg = format!(
            "RSA common-modulus parameters invalid (n={}, e1={}, e2={}; all must be > 1)",
            t.n, t.e1, t.e2
        );
        checks.push(CheckResult::warning("RSA common modulus", "W_KEY_RSA_INVALID", &msg));
        diagnostics.push(warning_diagnostic("W_KEY_RSA_INVALID", &msg, &rsa_repair()));
    } else if budget.remaining() == 0 || !budget.charge(200) {
        bounds.push("RSA common modulus attack skipped: budget exhausted".to_string());
        checks.push(CheckResult::skipped(
            "RSA common modulus",
            "attack budget exhausted",
        ));
    } else {
        // Any ciphertext sharing a non-trivial factor with n immediately factors n.
        for (label, c) in [("c1", &t.c1), ("c2", &t.c2)] {
            let g = mod_norm(c, &t.n).gcd(&t.n);
            if g > BigInt::one() && g < t.n {
                let q = &t.n / &g;
                if verify_rsa_factors(&t.n, &t.e1, &g, &q, None) {
                    let summary = format!(
                        "RSA modulus for target `{target_name}` factored via gcd({label}, n) > 1"
                    );
                    let w = build_witness(
                        "BRK-RSA-GCD",
                        "KeyRecovery",
                        &target_name,
                        &summary,
                        format!("p=0x{:x}, q=0x{:x}", g, q),
                        vec![
                            format!("computed gcd({label}, n) > 1"),
                            "verified p*q == n".to_string(),
                        ],
                        rsa_repair(),
                    );
                    checks.push(CheckResult::broken("RSA common modulus", "BRK-RSA-GCD", &summary));
                    witnesses.push(w);
                    break;
                }
            }
        }
        if witnesses.is_empty() {
            let eg = t.e1.extended_gcd(&t.e2);
            let g = eg.gcd.clone();
            searched.push(format!(
                "RSA common-modulus Bezout combination (gcd(e1,e2)={} bits)",
                g.bits()
            ));
            if let (Some(a), Some(b)) = (
                modpow_signed(&t.c1, &eg.x, &t.n),
                modpow_signed(&t.c2, &eg.y, &t.n),
            ) {
                let m_g = mod_norm(&(a * b), &t.n);
                let candidate = if g.is_one() {
                    Some(m_g)
                } else if let Ok(g_u32) = u32::try_from(&g) {
                    iroot_exact_big(&m_g, g_u32)
                } else {
                    None
                };
                if let Some(m) = candidate
                    && m.modpow(&t.e1, &t.n) == mod_norm(&t.c1, &t.n)
                    && m.modpow(&t.e2, &t.n) == mod_norm(&t.c2, &t.n)
                {
                    let summary = format!(
                        "RSA common-modulus plaintext recovered for target `{target_name}` via Bezout exponent combination"
                    );
                    let w = build_witness(
                        "BRK-RSA-COMMON-MODULUS",
                        "MessageRecovery",
                        &target_name,
                        &summary,
                        format!("m=0x{:x}", m),
                        vec![
                            "computed extended-gcd Bezout combination a*e1 + b*e2 = gcd(e1,e2) and combined c1^a * c2^b mod n"
                                .to_string(),
                            format!(
                                "verified m^e1 == c1 and m^e2 == c2 (mod n) for g={}",
                                g
                            ),
                        ],
                        vec![
                            "Never reuse the same RSA modulus with different exponents for related secrets; use distinct keys per identity"
                                .to_string(),
                        ],
                    );
                    checks.push(CheckResult::broken("RSA common modulus", "BRK-RSA-COMMON-MODULUS", &summary));
                    witnesses.push(w);
                } else {
                    checks.push(CheckResult::passed(
                        "RSA common modulus",
                        "Bezout combination did not yield a verified plaintext (gcd exponents > 1 or non-invertible ciphertext)",
                    ));
                    bounds.push(format!(
                        "RSA common-modulus combination completed without an exact verified plaintext (g={g})"
                    ));
                }
            } else {
                checks.push(CheckResult::skipped(
                    "RSA common modulus",
                    "ciphertext not invertible for negative Bezout exponent (gcd yielded no proper factor)",
                ));
            }
        }
    }
    let has_witness = !witnesses.is_empty();
    TargetAuditReport {
        target_name,
        target_kind: "rsa_common_modulus".to_string(),
        checks,
        witnesses,
        diagnostics,
        horizon: horizon_for(searched, bounds, unmodeled, has_witness),
    }
}

struct BatchGcdNode {
    product: BigInt,
    left: Option<Box<BatchGcdNode>>,
    right: Option<Box<BatchGcdNode>>,
    leaf: Option<usize>,
}

fn build_batch_gcd_tree(moduli: &[BigInt], lo: usize, hi: usize) -> BatchGcdNode {
    if hi - lo == 1 {
        return BatchGcdNode {
            product: moduli[lo].clone(),
            left: None,
            right: None,
            leaf: Some(lo),
        };
    }
    let mid = lo + (hi - lo) / 2;
    let left = build_batch_gcd_tree(moduli, lo, mid);
    let right = build_batch_gcd_tree(moduli, mid, hi);
    let product = &left.product * &right.product;
    BatchGcdNode {
        product,
        left: Some(Box::new(left)),
        right: Some(Box::new(right)),
        leaf: None,
    }
}

fn collect_batch_gcd_factors(
    node: &BatchGcdNode,
    rem_sq: &BigInt,
    valid: &[(usize, BigInt)],
    out: &mut [Option<BigInt>],
) {
    if let Some(local_idx) = node.leaf {
        let (orig_idx, ref ni) = valid[local_idx];
        // Bernstein remainder tree invariant: rem_sq == P mod ni^2 where ni | P.
        let q = rem_sq / ni;
        let g = ni.gcd(&q);
        if g > BigInt::one() && g < *ni {
            out[orig_idx] = Some(g);
        } else if g == *ni {
            // ni divides the product of all other moduli (cyclic shared-prime cover
            // such as [p1*p2, p2*p3, p3*p1], exact duplicate, or divisor).
            // Fall back to pairwise GCD for this leaf, preferring a proper factor.
            let mut dup_or_div: Option<BigInt> = None;
            for (j, (_, nj)) in valid.iter().enumerate() {
                if j == local_idx {
                    continue;
                }
                let gp = ni.gcd(nj);
                if gp > BigInt::one() && gp < *ni {
                    out[orig_idx] = Some(gp);
                    return;
                }
                if gp == *ni {
                    dup_or_div = Some(gp);
                }
            }
            out[orig_idx] = dup_or_div;
        }
        return;
    }
    if let (Some(left), Some(right)) = (&node.left, &node.right) {
        let left_sq = &left.product * &left.product;
        let right_sq = &right.product * &right.product;
        let left_rem = rem_sq % &left_sq;
        let right_rem = rem_sq % &right_sq;
        collect_batch_gcd_factors(left, &left_rem, valid, out);
        collect_batch_gcd_factors(right, &right_rem, valid, out);
    }
}

/// Bernstein product/remainder-tree batch GCD modulo `n_i^2`: returns for each
/// modulus `> 1` a non-trivial gcd with the product of all other valid moduli
/// (or `Some(n_i)` for exact duplicates/divisors when no proper factor exists).
/// Invalid entries (`<= 1`) are skipped without aborting the batch.
pub fn batch_gcd_shared_factors(moduli: &[BigInt]) -> Vec<Option<BigInt>> {
    let mut out = vec![None; moduli.len()];
    let valid: Vec<(usize, BigInt)> = moduli
        .iter()
        .enumerate()
        .filter(|(_, m)| **m > BigInt::one())
        .map(|(i, m)| (i, m.clone()))
        .collect();
    if valid.len() < 2 {
        return out;
    }
    let valid_moduli: Vec<BigInt> = valid.iter().map(|(_, m)| m.clone()).collect();
    let tree = build_batch_gcd_tree(&valid_moduli, 0, valid_moduli.len());
    // At the root, P == P mod P^2 since P >= 2.
    collect_batch_gcd_factors(&tree, &tree.product, &valid, &mut out);
    out
}

fn audit_rsa_moduli(t: &RsaModuliTarget, budget: &mut AttackBudget) -> TargetAuditReport {
    let target_name = t.label.clone().unwrap_or_else(|| "rsa_moduli".to_string());
    let mut checks = Vec::new();
    let mut witnesses = Vec::new();
    let mut diagnostics = Vec::new();
    let mut searched = Vec::new();
    let mut bounds = vec![format!("pairwise GCD over {} moduli", t.moduli.len())];
    let unmodeled = vec!["General-purpose large-integer factoring (NFS/ECM)".to_string()];

    let invalid_count = t.moduli.iter().filter(|m| **m <= BigInt::one()).count();
    if invalid_count > 0 {
        let msg = format!(
            "{invalid_count} invalid modulus entry/entries (<= 1) in `{target_name}`; skipped invalid entries and still audited remaining moduli"
        );
        checks.push(CheckResult::warning("RSA batch-GCD validation", "W_KEY_RSA_INVALID", &msg));
        diagnostics.push(warning_diagnostic("W_KEY_RSA_INVALID", &msg, &rsa_repair()));
    }

    let pair_count = t.moduli.len().saturating_mul(t.moduli.len().saturating_sub(1)) / 2;
    if pair_count > 0 && budget.charge(t.moduli.len().saturating_mul(16).max(1) as u64) {
        searched.push("RSA product-tree batch-GCD (Bernstein remainder tree mod n^2) shared-prime scan".to_string());
        let shared = batch_gcd_shared_factors(&t.moduli);
        for (i, g_opt) in shared.into_iter().enumerate() {
            let ni = &t.moduli[i];
            if let Some(g) = g_opt {
                if g > BigInt::one() && &g < ni {
                    let qi = ni / &g;
                    if &g * &qi == *ni {
                        let summary = format!(
                            "Shared RSA factor recovered for modulus {i} in `{target_name}`"
                        );
                        let w = build_witness(
                            "BRK-RSA-GCD",
                            "KeyRecovery",
                            &target_name,
                            &summary,
                            format!("shared_p=0x{:x}, q_i=0x{:x}", g, qi),
                            vec![
                                format!("remainder-tree batch-GCD gcd(n_{i}, product of other moduli) > 1"),
                                "verified shared factor * cofactor == n_i".to_string(),
                            ],
                            rsa_repair(),
                        );
                        checks.push(CheckResult::broken("RSA batch-GCD", "BRK-RSA-GCD", &summary));
                        witnesses.push(w);
                    }
                } else if &g == ni && *ni > BigInt::one() {
                    let dup_idx = t
                        .moduli
                        .iter()
                        .enumerate()
                        .find(|(j, m)| *j != i && **m == *ni)
                        .map(|(j, _)| j);
                    let summary = if let Some(j) = dup_idx {
                        format!(
                            "Duplicate RSA modulus detected at indices {i} and {j} in `{target_name}` (not a factoring/key-recovery break: gcd(n_i, n_j) == n_i)"
                        )
                    } else {
                        format!(
                            "RSA modulus {i} in `{target_name}` divides another supplied modulus (not a nontrivial factor: 1 < g < n required)"
                        )
                    };
                    checks.push(CheckResult::warning(
                        "RSA batch-GCD",
                        "W_KEY_RSA_DUPLICATE",
                        &summary,
                    ));
                    diagnostics.push(warning_diagnostic(
                        "W_KEY_RSA_DUPLICATE",
                        &summary,
                        &rsa_repair(),
                    ));
                }
            }
        }
    } else if pair_count > 0 {
        bounds.push("RSA batch-GCD skipped: attack budget exhausted".to_string());
        checks.push(CheckResult::skipped(
            "RSA batch-GCD",
            "attack budget exhausted",
        ));
    }
    if pair_count == 0 {
        checks.push(CheckResult::skipped(
            "RSA batch-GCD",
            "need at least 2 moduli",
        ));
    } else if witnesses.is_empty() && !checks.iter().any(|c| matches!(c.status, CheckStatus::Skipped { .. })) {
        checks.push(CheckResult::passed(
            "RSA batch-GCD",
            "no shared prime found among supplied moduli",
        ));
    }
    let has_witness = !witnesses.is_empty();
    TargetAuditReport {
        target_name,
        target_kind: "rsa_moduli".to_string(),
        checks,
        witnesses,
        diagnostics,
        horizon: horizon_for(searched, bounds, unmodeled, has_witness),
    }
}

// ---------------------------------------------------------------------------
// Discrete logarithm checks (BSGS + Pohlig-Hellman for smooth p-1)
// ---------------------------------------------------------------------------

fn factor_integer(n: &BigInt, max_ops: &mut u64) -> (BTreeMap<BigInt, u32>, bool) {
    let mut factors = BTreeMap::new();
    let mut x = n.clone();
    if x <= BigInt::one() {
        return (factors, true);
    }
    let mut count = 0u32;
    while x.is_even() {
        x >>= 1usize;
        count += 1;
    }
    if count > 0 {
        factors.insert(BigInt::from(2u64), count);
    }
    let mut d = BigInt::from(3u64);
    while &d * &d <= x {
        if *max_ops == 0 {
            return (factors, false);
        }
        *max_ops -= 1;
        let mut c = 0u32;
        while (&x % &d).is_zero() {
            x /= &d;
            c += 1;
        }
        if c > 0 {
            factors.insert(d.clone(), c);
        }
        d += 2u64;
        if d > BigInt::from(1_000_000u64) {
            break;
        }
    }
    if x > BigInt::one() {
        factors.insert(x, 1);
    }
    // If a large composite residue remains, we cannot trust completeness.
    let complete = factors.keys().all(is_probable_prime);
    (factors, complete)
}

fn audit_dlog(
    t: &DiscreteLogTarget,
    policy: &AuditPolicy,
    budget: &mut AttackBudget,
    fallback_name: &str,
) -> TargetAuditReport {
    let target_name = t.label.clone().unwrap_or_else(|| fallback_name.to_string());
    let mut checks = Vec::new();
    let mut witnesses = Vec::new();
    let mut diagnostics = Vec::new();
    let mut searched = Vec::new();
    let mut bounds = Vec::new();
    let unmodeled = vec![
        "Index calculus / NFS discrete log for large prime fields".to_string(),
        "Elliptic-curve / generic group DLP beyond BSGS/Pollard-rho budget".to_string(),
        "Small-subgroup / invalid-curve attacks".to_string(),
    ];

    let g = if t.p > BigInt::one() {
        mod_norm(&t.g, &t.p)
    } else {
        BigInt::zero()
    };
    let g_gcd = if t.p > BigInt::one() && !g.is_zero() {
        g.gcd(&t.p)
    } else {
        BigInt::zero()
    };
    if t.p <= BigInt::one() {
        let msg = format!("DLP modulus p={} is <= 1 (invalid)", t.p);
        checks.push(CheckResult::warning("DLP input validation", "W_KEY_DLOG_INVALID", &msg));
        diagnostics.push(warning_diagnostic(
            "W_KEY_DLOG_INVALID",
            &msg,
            &["Use a prime modulus p with prime-order subgroup >= policy minimum".to_string()],
        ));
    } else if g.is_zero() {
        let msg = "DLP generator g == 0 mod p (invalid)".to_string();
        checks.push(CheckResult::warning("DLP input validation", "W_KEY_DLOG_INVALID", &msg));
        diagnostics.push(warning_diagnostic(
            "W_KEY_DLOG_INVALID",
            &msg,
            &["Choose a non-zero generator g of a large prime-order subgroup".to_string()],
        ));
    } else if !g_gcd.is_one() {
        let msg = format!(
            "DLP generator g is not coprime to modulus p (gcd(g, p) = {g_gcd} > 1): g is not in Z_p^*"
        );
        checks.push(CheckResult::warning("DLP input validation", "W_KEY_DLOG_INVALID", &msg));
        diagnostics.push(warning_diagnostic(
            "W_KEY_DLOG_INVALID",
            &msg,
            &["Use an odd prime modulus p and a generator g with gcd(g, p) == 1".to_string()],
        ));
    } else if t.p.is_even() {
        let msg = format!(
            "DLP modulus p ({}-bit) is even (invalid DH/DLP modulus; expected an odd prime)",
            t.p.bits()
        );
        checks.push(CheckResult::warning("DLP input validation", "W_KEY_DLOG_INVALID", &msg));
        diagnostics.push(warning_diagnostic(
            "W_KEY_DLOG_INVALID",
            &msg,
            &["Use an odd prime modulus p with a large prime-order subgroup".to_string()],
        ));
    } else {
        let p_bits = t.p.bits();
        let eff_order_bits = t
            .order
            .as_ref()
            .filter(|o| **o > BigInt::one())
            .map(|o| o.bits())
            .unwrap_or(p_bits);
        bounds.push(format!("DLP p = {p_bits} bits"));
        if eff_order_bits < policy.min_ec_order_bits as u64 {
            let msg = format!(
                "DLP group/order size is {eff_order_bits} bits, below policy minimum {} bits",
                policy.min_ec_order_bits
            );
            checks.push(CheckResult::warning("DLP group size policy", "W_KEY_DLOG_SMALL", &msg));
            diagnostics.push(warning_diagnostic(
                "W_KEY_DLOG_SMALL",
                &msg,
                &[format!(
                    "Use a prime-order group of at least {} bits",
                    policy.min_ec_order_bits
                )],
            ));
        }

        let h = mod_norm(&t.h, &t.p);
        let p_is_prime = is_probable_prime(&t.p);
        if !p_is_prime {
            let msg = format!(
                "DLP modulus p ({p_bits}-bit) failed deterministic Miller-Rabin probable-prime check (composite modulus is invalid for prime-field DLP)"
            );
            checks.push(CheckResult::warning(
                "DLP input validation",
                "W_KEY_DLOG_INVALID",
                &msg,
            ));
            diagnostics.push(warning_diagnostic(
                "W_KEY_DLOG_INVALID",
                &msg,
                &["Use an odd prime modulus p with a large prime-order subgroup".to_string()],
            ));
        } else if let Some(o) = &t.order {
            if *o <= BigInt::one() || !((&t.p - BigInt::one()) % o).is_zero() || !g.modpow(o, &t.p).is_one() {
                let msg = format!(
                    "DLP explicit order is inconsistent with prime modulus p (require order > 1, order | p-1, and g^order == 1 mod p)"
                );
                checks.push(CheckResult::warning(
                    "DLP input validation",
                    "W_KEY_DLOG_INVALID",
                    &msg,
                ));
                diagnostics.push(warning_diagnostic(
                    "W_KEY_DLOG_INVALID",
                    &msg,
                    &["Supply a valid subgroup order dividing p - 1 with g^order == 1 (mod p)".to_string()],
                ));
            }
        }
        let mut recovered: Option<BigInt> = None;
        let mut budget_limited = false;

        // Direct bounded BSGS when an explicit bound is given (gcd(g, p) == 1 verified above).
        if let Some(ob) = t.order_bound {
            bounds.push(format!("BSGS order_bound = {ob}"));
            let max_order = 1u64 << policy.max_dlog_order_bits.min(42);
            if ob <= max_order {
                let cost = bsgs_cost(ob);
                if !budget.charge(cost) {
                    budget_limited = true;
                    bounds.push(format!(
                        "DLP BSGS (order_bound={ob}) skipped: budget exhausted"
                    ));
                } else {
                    searched.push(format!("DLP BSGS (order <= {ob})"));
                    if let Some(x) = bsgs_mod_p(&g, &h, &t.p, ob) {
                        let x_big = BigInt::from(x);
                        if verify_dlog(&t.g, &t.h, &t.p, &x_big) {
                            recovered = Some(x_big);
                        }
                    }
                }
            } else {
                checks.push(CheckResult::skipped(
                    "DLP BSGS",
                    format!("order bound {ob} exceeds policy 2^{}", policy.max_dlog_order_bits),
                ));
            }
        }

        // Cheap bounded small-subgroup confinement scan when no explicit order is
        // supplied (handles order-5 etc. even when p-1 factorization is incomplete
        // or p is composite). Respects policy.max_dlog_order_bits.
        let small_bound = (1u64 << policy.max_dlog_order_bits.min(16)).min(65_536);
        if recovered.is_none() && t.order.is_none() && small_bound >= 4 {
            let cost = bsgs_cost(small_bound);
            if budget.charge(cost) {
                searched.push(format!("DLP small-subgroup BSGS (order <= {small_bound})"));
                if let Some(x) = bsgs_mod_p(&g, &h, &t.p, small_bound) {
                    let x_big = BigInt::from(x);
                    if verify_dlog(&t.g, &t.h, &t.p, &x_big) {
                        recovered = Some(x_big);
                    }
                }
            }
        }

        // Smooth group-order Pohlig-Hellman (explicit order, factored p-1 for prime p,
        // or Carmichael lambda(p) for odd composite p with gcd(g, p) == 1).
        if recovered.is_none() {
            let mut order: Option<BigInt> = None;
            let mut order_factors: BTreeMap<BigInt, u32> = BTreeMap::new();
            let mut explicit_order_invalid = false;
            let mut proven_subgroup_order = false;

            if let Some(o) = &t.order {
                if *o <= BigInt::one() {
                    bounds.push("DLP explicit order <= 1 skipped".to_string());
                    checks.push(CheckResult::skipped(
                        "DLP Pohlig-Hellman",
                        "explicit order <= 1",
                    ));
                    explicit_order_invalid = true;
                } else {
                    searched.push("DLP Pohlig-Hellman (explicit group order)".to_string());
                    let allowed = budget.remaining().min(2_000_000);
                    let mut ops_budget = allowed;
                    let (of, of_complete) = if allowed == 0 {
                        (BTreeMap::new(), false)
                    } else {
                        factor_integer(o, &mut ops_budget)
                    };
                    budget.used_ops = budget.used_ops.saturating_add(allowed - ops_budget);
                    if allowed == 0 {
                        budget_limited = true;
                        bounds.push(
                            "DLP explicit-order factorization skipped: budget exhausted"
                                .to_string(),
                        );
                    } else if ops_budget == 0 && !of_complete {
                        budget_limited = true;
                        bounds.push(
                            "DLP explicit-order factorization stopped at budget limit"
                                .to_string(),
                        );
                    }
                    if !of.is_empty() {
                        bounds.push(format!(
                            "factored explicit order into {} candidate factor(s){}",
                            of.len(),
                            if of_complete { "" } else { " (incomplete)" }
                        ));
                    }
                    // Always reduce explicit order to exact ord(g) using known prime factors
                    // so quadratic residues with order = p-1 do not hit gamma == 1 in PH.
                    let mut ord = o.clone();
                    if g.modpow(&ord, &t.p).is_one() {
                        for q in of.keys() {
                            if !is_probable_prime(q) {
                                continue;
                            }
                            while (&ord % q).is_zero()
                                && g.modpow(&(&ord / q), &t.p).is_one()
                            {
                                ord /= q;
                            }
                        }
                        proven_subgroup_order = of_complete;
                    }
                    order_factors = of;
                    order = Some(ord);
                }
            } else if p_is_prime {
                let allowed = budget.remaining().min(2_000_000);
                let mut ops_budget = allowed;
                let (factors, complete) = if allowed == 0 {
                    (BTreeMap::new(), false)
                } else {
                    factor_integer(&(&t.p - BigInt::one()), &mut ops_budget)
                };
                budget.used_ops = budget.used_ops.saturating_add(allowed - ops_budget);
                if allowed == 0 {
                    budget_limited = true;
                    bounds.push("DLP p-1 factorization skipped: budget exhausted".to_string());
                } else if ops_budget == 0 && !complete {
                    budget_limited = true;
                    bounds.push("DLP p-1 factorization stopped at budget limit".to_string());
                }
                if !factors.is_empty() {
                    bounds.push(format!(
                        "factored p-1 into {} candidate factor(s){}",
                        factors.len(),
                        if complete { "" } else { " (incomplete)" }
                    ));
                }
                if complete {
                    let mut ord = &t.p - BigInt::one();
                    for q in factors.keys() {
                        while (&ord % q).is_zero()
                            && g.modpow(&(&ord / q), &t.p).is_one()
                        {
                            ord /= q;
                        }
                    }
                    order = Some(ord);
                    order_factors = factors;
                    proven_subgroup_order = true;
                } else {
                    // Check if g already lies in the smooth subgroup found so far.
                    let mut smooth_prod = BigInt::one();
                    for (q, exp) in &factors {
                        if is_probable_prime(q) {
                            smooth_prod *= q.pow(*exp);
                        }
                    }
                    if smooth_prod > BigInt::one() && g.modpow(&smooth_prod, &t.p).is_one() {
                        let mut ord = smooth_prod;
                        for q in factors.keys() {
                            if !is_probable_prime(q) {
                                continue;
                            }
                            while (&ord % q).is_zero()
                                && g.modpow(&(&ord / q), &t.p).is_one()
                            {
                                ord /= q;
                            }
                        }
                        order = Some(ord);
                        order_factors = factors;
                        proven_subgroup_order = true;
                    }
                }
            } else {
                // Composite modulus p: never assume group order is p - 1; compute
                // Carmichael's lambda(p) when p factors cleanly.
                bounds.push("DLP modulus p is composite (group order is not p - 1)".to_string());
                let allowed = budget.remaining().min(500_000);
                let mut ops_budget = allowed;
                let (p_factors, p_complete) = if allowed == 0 {
                    (BTreeMap::new(), false)
                } else {
                    factor_integer(&t.p, &mut ops_budget)
                };
                budget.used_ops = budget.used_ops.saturating_add(allowed - ops_budget);
                if p_complete {
                    let mut lambda = BigInt::one();
                    for (r, e) in &p_factors {
                        let phi_re = if *r == BigInt::from(2u32) && *e >= 3 {
                            BigInt::one() << ((*e - 2) as usize)
                        } else {
                            r.pow(*e - 1) * (r - BigInt::one())
                        };
                        lambda = (&lambda / lambda.gcd(&phi_re)) * &phi_re;
                    }
                    let mut l_ops = budget.remaining().min(500_000);
                    let l_allowed = l_ops;
                    let (lf, lf_complete) = factor_integer(&lambda, &mut l_ops);
                    budget.used_ops = budget.used_ops.saturating_add(l_allowed - l_ops);
                    if lf_complete && g.modpow(&lambda, &t.p).is_one() {
                        let mut ord = lambda;
                        for q in lf.keys() {
                            while (&ord % q).is_zero()
                                && g.modpow(&(&ord / q), &t.p).is_one()
                            {
                                ord /= q;
                            }
                        }
                        order = Some(ord);
                        order_factors = lf;
                        proven_subgroup_order = true;
                    }
                }
            }

            match order {
                None => {
                    if !explicit_order_invalid && p_is_prime {
                        checks.push(CheckResult::skipped(
                            "DLP Pohlig-Hellman",
                            "p-1 factorization incomplete and no explicit order supplied",
                        ));
                    } else if !explicit_order_invalid && !p_is_prime {
                        checks.push(CheckResult::skipped(
                            "DLP Pohlig-Hellman",
                            "composite modulus p could not be factored into a complete group order",
                        ));
                    }
                }
                Some(order) => {
                    if proven_subgroup_order && h.modpow(&order, &t.p) != BigInt::one() {
                        checks.push(CheckResult::passed(
                            "DLP subgroup membership",
                            "h is not in the subgroup generated by g (no DLP solution)",
                        ));
                    } else {
                        if let Ok(ord_u64) = u64::try_from(&order) {
                            let max_bsgs = 1u64 << policy.max_dlog_order_bits.min(42);
                            if ord_u64 <= max_bsgs {
                                let cost = bsgs_cost(ord_u64);
                                if !budget.charge(cost) {
                                    budget_limited = true;
                                    bounds.push(format!(
                                        "DLP BSGS over actual order {ord_u64} skipped: budget exhausted"
                                    ));
                                    checks.push(CheckResult::skipped(
                                        "DLP BSGS",
                                        "attack budget exhausted",
                                    ));
                                } else {
                                    searched.push(format!(
                                        "DLP BSGS over actual order <= {ord_u64}"
                                    ));
                                    if let Some(x) = bsgs_mod_p(&g, &h, &t.p, ord_u64) {
                                        let x_big = BigInt::from(x);
                                        if verify_dlog(&t.g, &t.h, &t.p, &x_big) {
                                            recovered = Some(x_big);
                                        }
                                    }
                                }
                            }
                        }
                        if recovered.is_none()
                            && let Some(x) = lenient_small_prime_power_solve(
                                &g,
                                &h,
                                &t.p,
                                &order,
                                &order_factors,
                                budget,
                                &mut budget_limited,
                                &mut searched,
                                &mut bounds,
                            )
                            && verify_dlog(&t.g, &t.h, &t.p, &x)
                        {
                            recovered = Some(x);
                        }
                    }
                }
            }
        }

        // Memoryless Pollard-rho fallback for explicit orders that were not
        // solved by bounded BSGS or Pohlig-Hellman.
        if recovered.is_none()
            && let Some(order) = &t.order
            && *order > BigInt::one()
        {
            let steps = budget.remaining().min(300_000) as usize;
            if steps == 0 {
                budget_limited = true;
                bounds.push("DLP Pollard-rho fallback skipped: budget exhausted".to_string());
            } else if !budget.charge(steps as u64) {
                budget_limited = true;
                bounds.push("DLP Pollard-rho fallback skipped: budget exhausted".to_string());
            } else {
                searched.push(format!(
                    "DLP Pollard-rho memoryless fallback (explicit order bits={}, steps={steps})",
                    order.bits()
                ));
                if let Some(x) = pollard_rho_mod_p(&g, &h, &t.p, order, steps)
                    && verify_dlog(&t.g, &t.h, &t.p, &x)
                {
                    recovered = Some(x);
                }
            }
        }

        if let Some(x) = recovered {
            let summary = format!(
                "Discrete logarithm recovered for target `{target_name}` (g^x == h mod p verified)"
            );
            let w = build_witness(
                "BRK-DLP-SMALL",
                "KeyRecovery",
                &target_name,
                &summary,
                format!("x=0x{:x}", x),
                vec![
                    format!("solved DLP mod p (order bits <= {})", t.p.bits()),
                    "independently verified g^x == h (mod p)".to_string(),
                ],
                vec![format!(
                    "Use a prime-order group of at least {} bits and avoid smooth p-1",
                    policy.min_ec_order_bits
                )],
            );
            checks.push(CheckResult::broken("DLP targeted attacks", "BRK-DLP-SMALL", &summary));
            witnesses.push(w);
        } else if budget_limited {
            checks.push(CheckResult::skipped(
                "DLP targeted attacks",
                "one or more checks skipped: attack budget exhausted",
            ));
        } else if checks.iter().all(|c| !matches!(c.status, CheckStatus::Skipped { .. })) {
            checks.push(CheckResult::passed(
                "DLP targeted attacks",
                "no discrete log recovered within BSGS/Pohlig-Hellman/Pollard-rho budget",
            ));
        }
    }
    let has_witness = !witnesses.is_empty();
    TargetAuditReport {
        target_name,
        target_kind: "discrete_log".to_string(),
        checks,
        witnesses,
        diagnostics,
        horizon: horizon_for(searched, bounds, unmodeled, has_witness),
    }
}

#[allow(clippy::too_many_arguments)]
fn lenient_small_prime_power_solve(
    g: &BigInt,
    h: &BigInt,
    p: &BigInt,
    order: &BigInt,
    factors: &BTreeMap<BigInt, u32>,
    budget: &mut AttackBudget,
    budget_limited: &mut bool,
    searched: &mut Vec<String>,
    bounds: &mut Vec<String>,
) -> Option<BigInt> {
    if *order <= BigInt::one() {
        bounds.push("DLP PH skipped: order <= 1".to_string());
        return None;
    }
    // Only attempt when order factorizes completely into probable primes.
    let mut ord = order.clone();
    let mut prime_powers: Vec<(BigInt, u32)> = Vec::new();
    for (q, _) in factors {
        if ord.is_one() {
            break;
        }
        if !is_probable_prime(q) {
            if (&ord % q).is_zero() {
                bounds.push(format!(
                    "DLP PH skipped: unfactored composite cofactor ({} bits)",
                    q.bits()
                ));
                return None;
            }
            continue;
        }
        let mut e = 0u32;
        while (&ord % q).is_zero() {
            ord /= q;
            e += 1;
        }
        if e > 0 {
            prime_powers.push((q.clone(), e));
        }
    }
    if !ord.is_one() {
        bounds.push(format!(
            "DLP order remaining unfactored cofactor bits {}",
            ord.bits()
        ));
        return None;
    }
    searched.push("DLP Pohlig-Hellman prime-power split + CRT".to_string());
    bounds.push(format!("PH over {} prime-power factor(s)", prime_powers.len()));

    let mut residues: Vec<(BigInt, BigInt)> = Vec::new(); // (x mod q^e, q^e)
    for (q, e) in prime_powers {
        let q_e = q.pow(e);
        let Some(q_u64) = q.to_u64() else {
            bounds.push("DLP PH skipped: prime factor does not fit u64".to_string());
            return None;
        };
        let max_factor = 1u64 << 24;
        if q_u64 > max_factor {
            bounds.push(format!("DLP PH skipped: prime factor {q_u64} > 2^24 budget"));
            return None;
        }
        let gamma = g.modpow(&(order / &q), p); // order q (fixed base for all p-adic digits)
        let mut x_partial = BigInt::zero();
        let mut ok = true;
        for j in 0..e {
            let qj = q.pow(j);
            let qj1 = q.pow(j + 1);
            let g_inv_x = {
                let gx = g.modpow(&x_partial, p);
                mod_inv(&gx, p)?
            };
            let base = mod_norm(&(h * &g_inv_x), p);
            let exp = order / &qj1;
            let hj = base.modpow(&exp, p);
            let digit_cost = if q_u64 <= 1_000_000 {
                bsgs_cost(q_u64)
            } else {
                200_000
            };
            if !budget.charge(digit_cost) {
                *budget_limited = true;
                bounds.push("DLP PH skipped: attack budget exhausted".to_string());
                return None;
            }
            let digit = if q_u64 <= 1_000_000 {
                bsgs_mod_p(&gamma, &hj, p, q_u64)
            } else {
                // Pollard-rho for larger prime-order digits.
                pollard_rho_mod_p(&gamma, &hj, p, &q, 200_000).and_then(|b| b.to_u64())
            };
            let Some(digit) = digit else {
                ok = false;
                break;
            };
            x_partial += BigInt::from(digit) * &qj;
        }
        if !ok {
            return None;
        }
        residues.push((mod_norm(&x_partial, &q_e), q_e));
    }
    // CRT combine: x = sum r_i * M_i * inv(M_i mod m_i) mod order
    let mut x = BigInt::zero();
    let m_total = order;
    for (ri, mi) in &residues {
        let big_m: BigInt = m_total / mi;
        let inv = mod_inv(&big_m, mi)?;
        x += ri * &big_m * inv;
    }
    Some(mod_norm(&x, m_total))
}

// ---------------------------------------------------------------------------
// ECDSA/Schnorr HNP
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LeakMode {
    Msb,
    Lsb,
}

fn audit_hnp(
    t: &EcdsaHnpTarget,
    policy: &AuditPolicy,
    budget: &mut AttackBudget,
    fallback_name: &str,
) -> TargetAuditReport {
    let target_name = t.label.clone().unwrap_or_else(|| fallback_name.to_string());
    let mut checks = Vec::new();
    let mut witnesses = Vec::new();
    let mut diagnostics = Vec::new();
    let mut searched = Vec::new();
    let mut bounds = Vec::new();
    let mut unmodeled = vec![
        "P256/P384 etc. public-key point verification when no public_key is supplied".to_string(),
        "Implicit-elimination/dual-attack HNP variants for very small biases".to_string(),
        "Lattice estimator exact BKZ/sieving cost beyond the built-in BKZ block cap (20)".to_string(),
    ];

    if t.curve_order_q <= BigInt::one() {
        let msg = format!("ECDSA/Schnorr curve_order_q={} is <= 1 (invalid)", t.curve_order_q);
        checks.push(CheckResult::warning("ECDSA/Schnorr HNP", "W_KEY_EC_INVALID", &msg));
        diagnostics.push(warning_diagnostic(
            "W_KEY_EC_INVALID",
            &msg,
            &[format!(
                "Use a standardized prime-order curve with order >= {} bits",
                policy.min_ec_order_bits
            )],
        ));
        return TargetAuditReport {
            target_name,
            target_kind: "ecdsa_hnp".to_string(),
            checks,
            witnesses,
            diagnostics,
            horizon: horizon_for(searched, bounds, unmodeled, false),
        };
    }
    if !is_probable_prime(&t.curve_order_q) {
        let msg = format!(
            "ECDSA/Schnorr curve_order_q ({}-bit) is composite (failed deterministic Miller-Rabin probable-prime check)",
            t.curve_order_q.bits()
        );
        checks.push(CheckResult::warning(
            "ECDSA/Schnorr curve order validation",
            "W_KEY_EC_INVALID",
            &msg,
        ));
        diagnostics.push(warning_diagnostic(
            "W_KEY_EC_INVALID",
            &msg,
            &[format!(
                "Use a standardized prime-order curve with prime order >= {} bits (e.g. P-256/P-384)",
                policy.min_ec_order_bits
            )],
        ));
        return TargetAuditReport {
            target_name,
            target_kind: "ecdsa_hnp".to_string(),
            checks,
            witnesses,
            diagnostics,
            horizon: horizon_for(searched, bounds, unmodeled, false),
        };
    }
    let q_bits = t.curve_order_q.bits();
    bounds.push(format!("curve order bits = {q_bits}, samples = {}", t.samples.len()));
    if q_bits < policy.min_ec_order_bits as u64 {
        let msg = format!(
            "ECDSA/Schnorr curve order is {q_bits} bits, below policy minimum {} bits",
            policy.min_ec_order_bits
        );
        checks.push(CheckResult::warning("ECDSA/Schnorr curve order policy", "W_KEY_EC_SMALL", &msg));
        diagnostics.push(warning_diagnostic(
            "W_KEY_EC_SMALL",
            &msg,
            &[format!(
                "Use a standardized prime-order curve with order >= {} bits (e.g. P-256/P-384)",
                policy.min_ec_order_bits
            )],
        ));
    }
    let leak_spec = match (t.leaked_msb_bits, t.leaked_lsb_bits) {
        (Some(msb), None) => Some((LeakMode::Msb, msb)),
        (None, Some(lsb)) => Some((LeakMode::Lsb, lsb)),
        (Some(_), Some(_)) => {
            checks.push(CheckResult::skipped(
                "ECDSA/Schnorr HNP",
                "specify only one of leaked_msb_bits / leaked_lsb_bits",
            ));
            return TargetAuditReport {
                target_name,
                target_kind: "ecdsa_hnp".to_string(),
                checks,
                witnesses,
                diagnostics,
                horizon: horizon_for(searched, bounds, unmodeled, false),
            };
        }
        (None, None) => None,
    };
    if let Some((_, leaked_bits)) = leak_spec
        && leaked_bits > 0
        && leaked_bits < q_bits as usize
    {
        let limit = BigInt::one() << leaked_bits;
        if let Some((idx, smp)) = t.samples.iter().enumerate().find(|(_, smp)| {
            let v = smp.leaked_value.clone().unwrap_or_else(BigInt::zero);
            v < BigInt::zero() || v >= limit
        }) {
            let v = smp.leaked_value.clone().unwrap_or_else(BigInt::zero);
            let msg = format!(
                "sample {idx} leaked_value=0x{:x} outside {}-bit leak range [0, 2^{})",
                v, leaked_bits, leaked_bits
            );
            bounds.push(format!("ECDSA/Schnorr HNP skipped: {msg}"));
            checks.push(CheckResult::skipped("ECDSA/Schnorr HNP", msg));
            return TargetAuditReport {
                target_name,
                target_kind: "ecdsa_hnp".to_string(),
                checks,
                witnesses,
                diagnostics,
                horizon: horizon_for(searched, bounds, unmodeled, false),
            };
        }
    }

    if t.samples.len() < 2 {
        checks.push(CheckResult::skipped(
            "ECDSA/Schnorr HNP",
            "need at least 2 samples",
        ));
    } else {
        let mut recovered: Option<(BigInt, bool)> = None;
        let mut budget_limited = false;

        // 1) Nonce reuse is O(m log m) via grouping by r and works regardless of
        //    max_hnp_samples or leaked-bit hints (never let a lattice cap hide an
        //    exact nonce-reuse break). Only emit verified KeyRecovery when confirmed
        //    by the curve equation ((k*G).x mod q == r) or public_key (d*G == pk).
        let mut reuse_group_verified = false;
        let mut unverified_reuse = false;
        let mut r_buckets: BTreeMap<&BigInt, Vec<usize>> = BTreeMap::new();
        for (idx, smp) in t.samples.iter().enumerate() {
            r_buckets.entry(&smp.r).or_default().push(idx);
        }
        let reuse_cost = (t.samples.len() as u64).max(1);
        if budget.charge(reuse_cost) {
            searched.push(
                "ECDSA/Schnorr nonce reuse (repeated r, incl. low-S k2 = q - k1 and Schnorr ±k)".to_string(),
            );
            let q = &t.curve_order_q;
            let malformed_ecdsa_count = t
                .samples
                .iter()
                .filter(|s| !is_well_formed_ecdsa_sample(s, q))
                .count();
            if malformed_ecdsa_count > 0 {
                let msg = format!(
                    "skipped {malformed_ecdsa_count} malformed ECDSA sample(s) (r or s outside (0, q)) during nonce-reuse cross-check"
                );
                bounds.push(msg.clone());
                checks.push(CheckResult::warning(
                    "ECDSA/Schnorr sample validation",
                    "W_KEY_EC_INVALID",
                    &msg,
                ));
                diagnostics.push(warning_diagnostic(
                    "W_KEY_EC_INVALID",
                    &msg,
                    &["Ensure every signature sample satisfies 0 < r < q and 0 < s < q".to_string()],
                ));
            }
            'reuse: for indices in r_buckets.values() {
                if indices.len() < 2 {
                    continue;
                }
                for p1 in 0..indices.len() {
                    let i = indices[p1];
                    for &j in &indices[(p1 + 1)..] {
                        let a = &t.samples[i];
                        let b = &t.samples[j];
                        let Some(r_inv) = mod_inv(&a.r, q) else {
                            continue;
                        };
                        let dz = mod_norm(&(&a.z - &b.z), q);
                        if is_well_formed_ecdsa_sample(a, q) && is_well_formed_ecdsa_sample(b, q) {
                            let sign_variants = [
                                mod_norm(&(&a.s - &b.s), q),
                                mod_norm(&(&a.s + &b.s), q),
                            ];
                            for ds in sign_variants {
                                if ds.is_zero() {
                                    continue;
                                }
                                if let Some(inv_ds) = mod_inv(&ds, q) {
                                    let k_candidate = mod_norm(&(&dz * inv_ds), q);
                                    let d_candidate =
                                        mod_norm(&((&a.s * &k_candidate - &a.z) * &r_inv), q);
                                    if let Some(group_ok) =
                                        verify_ecdsa_nonce_reuse_candidate(t, i, j, &d_candidate)
                                    {
                                        if group_ok {
                                            reuse_group_verified = true;
                                            recovered = Some((d_candidate, true));
                                            break 'reuse;
                                        } else {
                                            unverified_reuse = true;
                                        }
                                    }
                                }
                            }
                        }
                        // (c) Schnorr nonce reuse: s = ±k ± z*d mod q (incl. BIP-340 even-Y
                        //     negated nonce s1 = k + z1*d, s2 = -k + z2*d). Strictly requires
                        //     public_key or known-curve (k*G).x == r verification.
                        let schnorr_variants = [
                            (mod_norm(&(&a.s - &b.s), q), mod_norm(&(&a.z - &b.z), q)),
                            (mod_norm(&(&a.s + &b.s), q), mod_norm(&(&a.z + &b.z), q)),
                        ];
                        for (ds_schnorr, dz_schnorr) in schnorr_variants {
                            if dz_schnorr.is_zero() {
                                continue;
                            }
                            if let Some(inv_dz) = mod_inv(&dz_schnorr, q) {
                                for negate_challenge in [false, true] {
                                    let d_cand = if negate_challenge {
                                        mod_norm(&(-&ds_schnorr * &inv_dz), q)
                                    } else {
                                        mod_norm(&(&ds_schnorr * &inv_dz), q)
                                    };
                                    if verify_schnorr_nonce_reuse_candidate(
                                        t,
                                        &d_cand,
                                        negate_challenge,
                                    ) {
                                        reuse_group_verified = true;
                                        recovered = Some((d_cand, true));
                                        break 'reuse;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if recovered.is_none() && unverified_reuse {
                let msg = "repeated r detected, but cannot verify curve equation ((k*G).x mod q == r) or public key (d*G == pk) on unknown curve without public_key; refusing unverified KeyRecovery";
                checks.push(CheckResult::warning(
                    "ECDSA/Schnorr nonce reuse",
                    "W_KEY_EC_UNVERIFIED",
                    msg,
                ));
                diagnostics.push(warning_diagnostic(
                    "W_KEY_EC_UNVERIFIED",
                    msg,
                    &[
                        "Supply public_key or use a known curve order (P-256, P-384, secp256k1) so nonce reuse can be cryptographically verified".to_string(),
                    ],
                ));
            }
        } else {
            budget_limited = true;
            bounds.push(
                "ECDSA/Schnorr nonce-reuse check skipped: budget exhausted".to_string(),
            );
        }

        // 2) HNP lattice attack when a leak width is supplied (gated by max_hnp_samples).
        let effective_bkz = t.bkz_block_size.map(|b| b.clamp(2, 20));
        if recovered.is_none() && t.samples.len() > policy.max_hnp_samples {
            checks.push(CheckResult::skipped(
                "ECDSA/Schnorr HNP",
                format!(
                    "sample count {} exceeds policy max {}",
                    t.samples.len(),
                    policy.max_hnp_samples
                ),
            ));
            unmodeled.push(
                "BKZ block sizes above the pure-Rust cap (20) or more samples than policy max".to_string(),
            );
        } else if recovered.is_none() && budget_limited {
            checks.push(CheckResult::skipped(
                "ECDSA/Schnorr HNP",
                "attack budget exhausted before HNP lattice",
            ));
        } else if recovered.is_none() {
            match leak_spec {
                None => {
                    checks.push(CheckResult::skipped(
                        "ECDSA/Schnorr HNP",
                        "no nonce reuse found and no leak width supplied (leaked_msb_bits / leaked_lsb_bits)",
                    ));
                    unmodeled.push(
                        "Unbiased ECDSA/Schnorr signatures (no nonce leak specified)".to_string(),
                    );
                }
                Some((_, leaked_bits)) if leaked_bits == 0 || leaked_bits >= q_bits as usize => {
                    checks.push(CheckResult::skipped(
                        "ECDSA/Schnorr HNP",
                        format!("invalid leak width {leaked_bits} for {q_bits}-bit order"),
                    ));
                }
                Some((_, leaked_bits))
                    if t.public_key.is_none()
                        && t.samples.len().saturating_mul(leaked_bits) < q_bits as usize =>
                {
                    checks.push(CheckResult::skipped(
                        "ECDSA/Schnorr HNP",
                        format!(
                            "HNP instance is underdetermined without public_key ({} samples * {} leaked bits < {}-bit curve order); cannot uniquely verify recovered secret",
                            t.samples.len(),
                            leaked_bits,
                            q_bits
                        ),
                    ));
                }
                Some((leak_mode, leaked_bits)) => {
                    if let Some(bs) = t.bkz_block_size
                        && bs != effective_bkz.unwrap_or(10)
                    {
                        bounds.push(format!(
                            "requested bkz_block_size={bs}; clamped to supported BKZ range 2..=20 (using {})",
                            effective_bkz.unwrap_or(10)
                        ));
                    }
                    let hnp_cost = (t.samples.len() as u64).saturating_mul(1000).max(1);
                    if !budget.charge(hnp_cost) {
                        bounds.push(format!(
                            "ECDSA/Schnorr HNP lattice (m={}) skipped: budget exhausted",
                            t.samples.len()
                        ));
                        checks.push(CheckResult::skipped(
                            "ECDSA/Schnorr HNP",
                            "attack budget exhausted before lattice reduction",
                        ));
                    } else {
                        searched.push(format!(
                            "ECDSA/Schnorr HNP lattice (LLL -> BKZ-{}, leak={:?} {} bits, m={})",
                            effective_bkz.unwrap_or(10),
                            leak_mode,
                            leaked_bits,
                            t.samples.len()
                        ));
                        let mut lattice_samples = Vec::with_capacity(t.samples.len());
                        if leak_mode == LeakMode::Msb {
                            for smp in &t.samples {
                                lattice_samples.push(HnpSample {
                                    r: smp.r.clone(),
                                    s: smp.s.clone(),
                                    h: smp.z.clone(),
                                    known_msb_bits: leaked_bits,
                                    known_msb_val: smp
                                        .leaked_value
                                        .clone()
                                        .unwrap_or_else(BigInt::zero),
                                });
                            }
                        } else {
                            let two_l = BigInt::one() << leaked_bits;
                            for smp in &t.samples {
                                let a = mod_norm(
                                    &smp.leaked_value.clone().unwrap_or_else(BigInt::zero),
                                    &two_l,
                                );
                                let s_prime = mod_norm(&(&smp.s * &two_l), &t.curve_order_q);
                                let h_prime =
                                    mod_norm(&(&smp.z - &smp.s * &a), &t.curve_order_q);
                                lattice_samples.push(HnpSample {
                                    r: smp.r.clone(),
                                    s: s_prime,
                                    h: h_prime,
                                    known_msb_bits: leaked_bits,
                                    known_msb_val: BigInt::zero(),
                                });
                            }
                            bounds.push(format!(
                                "LSB leak transformed to MSB-zero bias via s'=2^{leaked_bits} s, h'=z-s*a"
                            ));
                        }
                        let verifier =
                            |d: &BigInt| verify_ecdsa_hnp_candidate(t, leak_mode, leaked_bits, d);
                        if let Some(d) = solve_hnp_lattice_with_block(
                            &t.curve_order_q,
                            &lattice_samples,
                            Some(&verifier),
                            effective_bkz,
                        ) && verify_ecdsa_hnp_candidate(t, leak_mode, leaked_bits, &d)
                        {
                            recovered = Some((d, false));
                        }
                    }
                }
            }
        } else if recovered.is_some() {
            // A verified nonce-reuse break already settles the target.
            bounds.push(
                "ECDSA/Schnorr HNP lattice not attempted: nonce reuse already recovered the secret"
                    .to_string(),
            );
        }

        if let Some((d, via_reuse)) = recovered {
            let summary = if via_reuse {
                format!("ECDSA/Schnorr nonce reuse recovered secret for target `{target_name}`")
            } else {
                format!(
                    "ECDSA/Schnorr biased-nonce HNP recovered secret for target `{target_name}`"
                )
            };
            let trace_steps = if via_reuse {
                if reuse_group_verified {
                    vec![
                        "detected repeated r across signatures and solved for nonce k (same-sign or low-S negated)".to_string(),
                        "verified group equation ((k*G).x mod q == r and/or sk*G == pk) and nonce consistency".to_string(),
                    ]
                } else {
                    vec![
                        "detected repeated r across signatures and solved for nonce k".to_string(),
                        "verified algebraic nonce consistency across repeated-r samples (no public_key or known curve order supplied)".to_string(),
                    ]
                }
            } else {
                let (leak_mode, leaked_bits) = leak_spec.unwrap_or((LeakMode::Msb, 0));
                vec![
                    format!(
                        "used {} samples with {:?} leak of {} bits",
                        t.samples.len(),
                        leak_mode,
                        leaked_bits
                    ),
                    "verified every signature equation, nonce leak constraint, and optional public key".to_string(),
                ]
            };
            let w = build_witness(
                "BRK-ECDSA-HNP",
                "KeyRecovery",
                &target_name,
                &summary,
                format!("sk=0x{:x}", d),
                trace_steps,
                vec![
                    "Use RFC 6979 deterministic nonces or fresh CSPRNG nonces with full width".to_string(),
                    "Never expose top/bottom bits of ECDSA/Schnorr nonces".to_string(),
                ],
            );
            checks.push(CheckResult::broken("ECDSA/Schnorr HNP", "BRK-ECDSA-HNP", &summary));
            witnesses.push(w);
        } else if !checks.iter().any(|c| matches!(c.status, CheckStatus::Skipped { .. })) {
            checks.push(CheckResult::passed(
                "ECDSA/Schnorr HNP",
                format!(
                    "no secret scalar recovered within LLL/BKZ-{} budget",
                    effective_bkz.unwrap_or(10)
                ),
            ));
            unmodeled.push(
                "BKZ block sizes above the pure-Rust cap (20) or more samples than policy max".to_string(),
            );
        }
    }

    if t.public_key.is_some() {
        searched.push("ECDSA/Schnorr public key verification sk*G == pk".to_string());
    } else {
        unmodeled.push("Public key equation sk*G == pk (no public_key supplied)".to_string());
    }
    let has_witness = !witnesses.is_empty();
    TargetAuditReport {
        target_name,
        target_kind: "ecdsa_hnp".to_string(),
        checks,
        witnesses,
        diagnostics,
        horizon: horizon_for(searched, bounds, unmodeled, has_witness),
    }
}

// ---------------------------------------------------------------------------
// Small-LWE lattice attack (q-ary CVP + Kannan embedding)
// ---------------------------------------------------------------------------

/// Exact Gaussian elimination solver for `A * s == b (mod q)` over Z_q.
/// Returns `Some(s)` when a unique solution exists using invertible pivots mod q.
fn solve_linear_mod_q(a: &[Vec<BigInt>], b: &[BigInt], q: &BigInt) -> Option<Vec<BigInt>> {
    let m = a.len();
    let n = a.first()?.len();
    if m < n || b.len() != m || *q <= BigInt::one() {
        return None;
    }
    let mut mat: Vec<Vec<BigInt>> = a
        .iter()
        .enumerate()
        .map(|(i, row)| {
            let mut r: Vec<BigInt> = row.iter().map(|x| mod_norm(x, q)).collect();
            r.push(mod_norm(&b[i], q));
            r
        })
        .collect();
    let mut pivot_row = 0usize;
    let mut pivot_cols = Vec::with_capacity(n);
    for col in 0..n {
        let found = (pivot_row..m).find(|&r| mod_inv(&mat[r][col], q).is_some());
        let Some(r) = found else {
            return None;
        };
        mat.swap(pivot_row, r);
        let inv = mod_inv(&mat[pivot_row][col], q)?;
        for entry in &mut mat[pivot_row][col..=n] {
            *entry = mod_norm(&(&*entry * &inv), q);
        }
        for row in 0..m {
            if row == pivot_row || mat[row][col].is_zero() {
                continue;
            }
            let factor = mat[row][col].clone();
            for c in col..=n {
                let sub = &factor * &mat[pivot_row][c];
                mat[row][c] = mod_norm(&(&mat[row][c] - sub), q);
            }
        }
        pivot_cols.push((pivot_row, col));
        pivot_row += 1;
    }
    let mut s = vec![BigInt::zero(); n];
    for (r, c) in pivot_cols {
        s[c] = mod_norm(&mat[r][n], q);
    }
    Some(s)
}

fn audit_lwe(
    t: &SmallLweTarget,
    policy: &AuditPolicy,
    budget: &mut AttackBudget,
    fallback_name: &str,
) -> TargetAuditReport {
    let target_name = t.label.clone().unwrap_or_else(|| fallback_name.to_string());
    let mut checks = Vec::new();
    let mut witnesses = Vec::new();
    let mut diagnostics = Vec::new();
    let mut searched = Vec::new();
    let mut bounds = Vec::new();
    let unmodeled = vec![
        "Large LWE instances (dimension > budget or large BKZ/sieving blocks)".to_string(),
        "Dual/primal scaling variants and modulus-switching attacks".to_string(),
    ];

    let m = t.a.len();
    let n = t.a.first().map_or(0, Vec::len);
    let dim = m + n;
    bounds.push(format!("LWE A is {m}x{n}, q = {} bits", t.q.bits()));
    if m == 0
        || n == 0
        || t.b.len() != m
        || t.a.iter().any(|r| r.len() != n)
        || t.q <= BigInt::one()
        || t.secret_bound.as_ref().is_some_and(|b| b < &BigInt::zero())
    {
        let msg = "malformed LWE dimensions, q <= 1, or negative secret_bound".to_string();
        checks.push(CheckResult::warning("Small-LWE lattice", "W_KEY_LWE_INVALID", &msg));
        diagnostics.push(warning_diagnostic(
            "W_KEY_LWE_INVALID",
            &msg,
            &["Supply a rectangular m x n matrix A, length-m vector b, and modulus q > 1".to_string()],
        ));
    } else if dim + 1 > budget.max_lattice_dim.min(policy.max_lwe_dim) {
        checks.push(CheckResult::skipped(
            "Small-LWE lattice",
            format!("lattice dimension {dim} exceeds budget {}", budget.max_lattice_dim.min(policy.max_lwe_dim)),
        ));
    } else {
        let error_bound = t
            .error_bound
            .clone()
            .unwrap_or_else(|| (t.q.clone() >> 4usize).max(BigInt::one()));
        bounds.push(format!("error_bound = {}", error_bound));
        if error_bound < BigInt::zero() {
            let msg = "LWE error_bound is negative".to_string();
            checks.push(CheckResult::warning("Small-LWE lattice", "W_KEY_LWE_INVALID", &msg));
            diagnostics.push(warning_diagnostic(
                "W_KEY_LWE_INVALID",
                &msg,
                &["Specify a non-negative error_bound".to_string()],
            ));
            return TargetAuditReport {
                target_name,
                target_kind: "small_lwe".to_string(),
                checks,
                witnesses,
                diagnostics,
                horizon: horizon_for(searched, bounds, unmodeled, false),
            };
        }
        if &error_bound * BigInt::from(2u32) + BigInt::one() >= t.q {
            let msg = format!(
                "LWE error_bound ({}) covers the entire modulus q ({}): 2*error_bound + 1 >= q, so every secret trivially satisfies the bound (vacuous target)",
                error_bound, t.q
            );
            checks.push(CheckResult::warning("Small-LWE lattice", "W_KEY_LWE_INVALID", &msg));
            diagnostics.push(warning_diagnostic(
                "W_KEY_LWE_INVALID",
                &msg,
                &["Specify an error_bound strictly smaller than floor((q - 1) / 2)".to_string()],
            ));
            return TargetAuditReport {
                target_name,
                target_kind: "small_lwe".to_string(),
                checks,
                witnesses,
                diagnostics,
                horizon: horizon_for(searched, bounds, unmodeled, false),
            };
        }
        let mut found_s: Option<Vec<BigInt>> = None;

        // 0) Exact linear solve over Z_q when error_bound == 0 (handles arbitrary uniform s).
        if error_bound.is_zero() {
            searched.push("Small-LWE exact linear solve mod q (noiseless e=0)".to_string());
            if let Some(s_cand) = solve_linear_mod_q(&t.a, &t.b, &t.q)
                && verify_lwe_candidate(t, &s_cand, &error_bound)
            {
                found_s = Some(s_cand);
            }
        }
        // Trivial zero-secret check.
        if found_s.is_none() {
            let zero_s = vec![BigInt::zero(); n];
            if verify_lwe_candidate(t, &zero_s, &error_bound) {
                found_s = Some(zero_s);
            }
        }

        let block = t.block_size.unwrap_or(10).clamp(2, 20);
        if found_s.is_none() {
            if let Some(req) = t.block_size
                && req != block
            {
                bounds.push(format!(
                    "requested block_size={req}; engine uses clamped block={block}"
                ));
            }
            let reduction_cost = (dim as u64)
                .saturating_pow(3)
                .saturating_mul(2)
                .saturating_add(
                    (dim as u64)
                        .saturating_mul(block as u64)
                        .saturating_mul(8),
                )
                .max(1);
            if !budget.charge(reduction_cost) {
                bounds.push(format!(
                    "Small-LWE lattice reduction (dim={dim}, block={block}) skipped: budget exhausted"
                ));
                checks.push(CheckResult::skipped(
                    "Small-LWE lattice",
                    "attack budget exhausted before lattice reduction",
                ));
                return TargetAuditReport {
                    target_name,
                    target_kind: "small_lwe".to_string(),
                    checks,
                    witnesses,
                    diagnostics,
                    horizon: horizon_for(searched, bounds, unmodeled, false),
                };
            }
            let b_norm: Vec<BigInt> = t.b.iter().map(|bi| mod_norm(bi, &t.q)).collect();

            // 1) For general uniform-secret LWE (secret_bound is None), solve BDD on the
            //    m-dim q-ary image lattice Lambda_q(A) with zero secret-coordinate penalty,
            //    then invert A*s == v (mod q) for s.
            if t.secret_bound.is_none()
                && let Ok(img_basis) = q_ary_image(&t.a, &t.q)
            {
                searched.push(format!(
                    "Small-LWE q-ary image Lambda_q(A) BDD + linear solve (dim={m})"
                ));
                let mut img_red = lll_reduce(&img_basis, 0.99);
                if block > 2 {
                    img_red = bkz_reduce(&img_red, block, 4);
                }
                let v = babai_cvp(&img_red, &b_norm);
                if let Some(s_cand) = solve_linear_mod_q(&t.a, &v, &t.q)
                    && verify_lwe_candidate(t, &s_cand, &error_bound)
                {
                    found_s = Some(s_cand);
                }
                // Kannan embedding on Lambda_q(A): dim m+1, row [-b | M] finds short (e, M).
                if found_s.is_none() {
                    let m_embed = {
                        let bound_bits = error_bound.bits().max(1);
                        (BigInt::one() << (bound_bits + 3)) * BigInt::from(m as u64 + 1)
                    };
                    let emb_dim = m + 1;
                    let mut emb: Vec<Vec<BigInt>> = Vec::with_capacity(emb_dim);
                    for row in &img_basis {
                        let mut r = vec![BigInt::zero(); emb_dim];
                        r[..m].clone_from_slice(row);
                        emb.push(r);
                    }
                    let mut trow = vec![BigInt::zero(); emb_dim];
                    for i in 0..m {
                        trow[i] = mod_norm(&(-&b_norm[i]), &t.q);
                    }
                    trow[m] = m_embed.clone();
                    emb.push(trow);
                    let mut red = lll_reduce(&emb, 0.99);
                    if block > 2 {
                        red = bkz_reduce(&red, block, 4);
                    }
                    for row in &red {
                        let last = &row[m];
                        if last == &m_embed || last == &(-&m_embed) {
                            let sign = if last == &m_embed {
                                BigInt::one()
                            } else {
                                -BigInt::one()
                            };
                            // v_i = b_i + e_i_signed (since A*s - b = -e).
                            let v_cand: Vec<BigInt> = (0..m)
                                .map(|i| mod_norm(&(&b_norm[i] + &row[i] * &sign), &t.q))
                                .collect();
                            if let Some(s_cand) = solve_linear_mod_q(&t.a, &v_cand, &t.q)
                                && verify_lwe_candidate(t, &s_cand, &error_bound)
                            {
                                found_s = Some(s_cand);
                                break;
                            }
                        }
                    }
                }
            }

            // 2) Primal Bai-Galbraith embedding [A^T | I_n] (for small-secret LWE or fallback).
            if found_s.is_none() {
                searched.push(format!(
                    "Small-LWE primal q-ary lattice (LLL/BKZ + Babai CVP/embedding, dim={dim})"
                ));
                let mut basis: Vec<Vec<BigInt>> = Vec::with_capacity(dim);
                for j in 0..n {
                    let mut row = vec![BigInt::zero(); dim];
                    for i in 0..m {
                        row[i] = mod_norm(&t.a[i][j], &t.q);
                    }
                    row[m + j] = BigInt::one();
                    basis.push(row);
                }
                for i in 0..m {
                    let mut row = vec![BigInt::zero(); dim];
                    row[i] = t.q.clone();
                    basis.push(row);
                }
                let mut reduced = lll_reduce(&basis, 0.99);
                if block > 2 {
                    reduced = bkz_reduce(&reduced, block, 4);
                }

                // Babai CVP: target (b, 0)
                let mut target_vec = vec![BigInt::zero(); dim];
                for i in 0..m {
                    target_vec[i] = b_norm[i].clone();
                }
                let closest = babai_cvp(&reduced, &target_vec);
                let s_cand: Vec<BigInt> = closest[m..m + n]
                    .iter()
                    .map(|x| mod_norm(x, &t.q))
                    .map(|x| if x > (&t.q >> 1usize) { x - &t.q } else { x })
                    .collect();
                if verify_lwe_candidate(t, &s_cand, &error_bound) {
                    found_s = Some(s_cand);
                }

                // Kannan embedding fallback: add row [-b^T | 0 | M] in dimension dim+1.
                if found_s.is_none() {
                    let m_embed = {
                        let bound_bits = error_bound.bits().max(1);
                        (BigInt::one() << (bound_bits + 3)) * BigInt::from((m + n) as u64 + 1)
                    };
                    let emb_dim = dim + 1;
                    let mut emb_basis: Vec<Vec<BigInt>> = Vec::with_capacity(emb_dim);
                    for row in &basis {
                        let mut r = vec![BigInt::zero(); emb_dim];
                        r[..dim].clone_from_slice(row);
                        emb_basis.push(r);
                    }
                    let mut trow = vec![BigInt::zero(); emb_dim];
                    for i in 0..m {
                        trow[i] = mod_norm(&(-&t.b[i]), &t.q);
                    }
                    trow[dim] = m_embed.clone();
                    emb_basis.push(trow);
                    let mut red = lll_reduce(&emb_basis, 0.99);
                    if block > 2 {
                        red = bkz_reduce(&red, block, 4);
                    }
                    for row in &red {
                        let last = &row[dim];
                        if last == &m_embed || last == &(-&m_embed) {
                            let sign = if last == &m_embed {
                                BigInt::one()
                            } else {
                                -BigInt::one()
                            };
                            let cand: Vec<BigInt> = row[m..m + n]
                                .iter()
                                .map(|x| {
                                    let v = mod_norm(&(x * &sign), &t.q);
                                    if v > (&t.q >> 1usize) { v - &t.q } else { v }
                                })
                                .collect();
                            if verify_lwe_candidate(t, &cand, &error_bound) {
                                found_s = Some(cand);
                                break;
                            }
                        }
                    }
                }
            }
        }

        if let Some(s) = found_s {
            let secret_str = s
                .iter()
                .map(|x| format!("0x{:x}", x))
                .collect::<Vec<_>>()
                .join(",");
            let summary = format!("Small-LWE secret recovered for target `{target_name}` via lattice reduction");
            let w = build_witness(
                "BRK-LWE-LATTICE",
                "KeyRecovery",
                &target_name,
                &summary,
                format!("s=[{secret_str}]"),
                vec![
                    format!("solved LWE instance (linear mod q / q-ary image BDD / primal lattice, dim={dim})"),
                    "independently verified ||(A*s - b) mod q||_inf <= error_bound".to_string(),
                ],
                vec![
                    "Increase LWE dimension/modulus to meet your security target and keep error distribution wide enough".to_string(),
                ],
            );
            checks.push(CheckResult::broken("Small-LWE lattice", "BRK-LWE-LATTICE", &summary));
            witnesses.push(w);
        } else {
            checks.push(CheckResult::passed(
                "Small-LWE lattice",
                "no secret vector found within LLL/BKZ + babai/embedding budget",
            ));
        }
    }
    let has_witness = !witnesses.is_empty();
    TargetAuditReport {
        target_name,
        target_kind: "small_lwe".to_string(),
        checks,
        witnesses,
        diagnostics,
        horizon: horizon_for(searched, bounds, unmodeled, has_witness),
    }
}

// ---------------------------------------------------------------------------
// Custom S-box checks
// ---------------------------------------------------------------------------

fn audit_sbox(
    t: &CustomSBoxTarget,
    policy: &AuditPolicy,
    fallback_name: &str,
) -> TargetAuditReport {
    let target_name = t.label.clone().unwrap_or_else(|| fallback_name.to_string());
    let mut checks = Vec::new();
    let mut diagnostics = Vec::new();
    let witnesses = Vec::new();
    let searched = vec![format!(
        "Custom S-box differential/linear/boomerang table audit ({})",
        t.name
    )];
    let mut bounds = Vec::new();
    let mut unmodeled = vec![
        "Full cipher trail search / LRAT tightness bound requires cipher IR (SPN linear layer & key schedule)".to_string(),
        "Statistical / algebraic invariant attacks beyond DDT/LAT/BCT".to_string(),
    ];
    let n = t.table.len();
    if n < 4 || !n.is_power_of_two() {
        let msg = format!("S-box table length {n} is not a power of two >= 4");
        checks.push(CheckResult::warning("Custom S-box table", "W_SYM_WEAK_SBOX", &msg));
        diagnostics.push(warning_diagnostic(
            "W_SYM_WEAK_SBOX",
            &msg,
            &["Provide a 2^k-entry S-box table with k >= 2".to_string()],
        ));
        return TargetAuditReport {
            target_name,
            target_kind: "custom_sbox".to_string(),
            checks,
            witnesses,
            diagnostics,
            horizon: horizon_for(searched, bounds, unmodeled, false),
        };
    }
    let report: SBoxReport = analyze_sbox(&t.name, &t.table);
    bounds.push(format!(
        "{} entries, {} bits; max_ddt={}, max_lat={}, max_bct={}, degree={}",
        report.size, report.bits, report.max_ddt, report.max_lat, report.max_bct, report.algebraic_degree_est
    ));
    let bits = report.bits;
    let ddt_limit = policy.sbox_max_ddt.unwrap_or(match bits {
        4 => 4,
        5 => 8,
        6 => 8,
        7 => 16,
        8 => 4,
        _ => 1u32 << ((bits + 1) / 2),
    });
    let lat_limit = policy.sbox_max_lat.unwrap_or_else(|| match bits {
        0..=2 => 0, // Every 2-bit S-box is affine (max_LAT = 2 = N/2)
        3 => 2,     // Strict < N/2 = 4 so 100%-linear 3-bit S-boxes warn
        _ => 1i32 << ((bits + 1) / 2),
    });
    let mut weak = false;
    if !report.is_bijective {
        weak = true;
        let msg = format!(
            "S-box `{}` is not bijective (not a permutation over {}-bit words)",
            report.name, bits
        );
        checks.push(CheckResult::warning("S-box bijectivity", "W_SYM_WEAK_SBOX", &msg));
        diagnostics.push(warning_diagnostic(
            "W_SYM_WEAK_SBOX",
            &msg,
            &["Use a bijective S-box or declare it as a non-permutation component".to_string()],
        ));
    }
    if report.max_ddt > ddt_limit {
        weak = true;
        let msg = format!(
            "S-box `{}` has weak differential uniformity: max_DDT={} > {}",
            report.name, report.max_ddt, ddt_limit
        );
        let repairs = vec![
            "Use an AES-grade / APN-like S-box (e.g. inverse over GF(2^8) with affine transform)".to_string(),
        ];
        checks.push(CheckResult::warning("S-box differential uniformity", "W_SYM_WEAK_SBOX", &msg));
        diagnostics.push(warning_diagnostic("W_SYM_WEAK_SBOX", &msg, &repairs));
    }
    if report.max_lat > lat_limit {
        weak = true;
        let msg = format!(
            "S-box `{}` has weak linear bias: max_LAT={} > {}",
            report.name, report.max_lat, lat_limit
        );
        let repairs = vec!["Choose an S-box with lower linear hull bias (AES: max_LAT=16 for 8-bit)".to_string()];
        checks.push(CheckResult::warning("S-box linear bias", "W_SYM_WEAK_SBOX", &msg));
        diagnostics.push(warning_diagnostic("W_SYM_WEAK_SBOX", &msg, &repairs));
    }
    if !weak {
        checks.push(CheckResult::passed(
            "Custom S-box table",
            format!(
                "bijective={} max_DDT={} <= {} and max_LAT={} <= {}",
                report.is_bijective, report.max_ddt, ddt_limit, report.max_lat, lat_limit
            ),
        ));
    }
    if t.rounds.is_some() && t.branch_number.is_some() {
        unmodeled.push("Generic LRAT active-S-box certificate (table-only target; supply cipher IR for certified bounds)".to_string());
    }
    unmodeled.retain(|s| !s.starts_with("Full cipher trail search") || t.rounds.is_none());
    TargetAuditReport {
        target_name,
        target_kind: "custom_sbox".to_string(),
        checks,
        witnesses,
        diagnostics,
        horizon: horizon_for(searched, bounds, unmodeled, false),
    }
}

// ---------------------------------------------------------------------------
// Public audit entry points
// ---------------------------------------------------------------------------

fn audit_one(
    target: &ConcreteTarget,
    policy: &AuditPolicy,
    budget: &mut AttackBudget,
    fallback_name: &str,
    owner_key_validation: bool,
) -> TargetAuditReport {
    match target {
        ConcreteTarget::RsaKey(t) => audit_rsa_key(t, policy, budget, fallback_name, owner_key_validation),
        ConcreteTarget::RsaBroadcast(t) => audit_rsa_broadcast(t, budget),
        ConcreteTarget::RsaCommonModulus(t) => audit_common_modulus(t, budget),
        ConcreteTarget::RsaModuli(t) => audit_rsa_moduli(t, budget),
        ConcreteTarget::DiscreteLog(t) => audit_dlog(t, policy, budget, fallback_name),
        ConcreteTarget::EcdsaHnp(t) => audit_hnp(t, policy, budget, fallback_name),
        ConcreteTarget::SmallLwe(t) => audit_lwe(t, policy, budget, fallback_name),
        ConcreteTarget::CustomSBox(t) => audit_sbox(t, policy, fallback_name),
    }
}

pub fn audit_targets(
    targets: &[ConcreteTarget],
    policy: &AuditPolicy,
    budget: &mut AttackBudget,
) -> ConcreteAuditReport {
    audit_targets_inner(targets, policy, budget, false)
}

fn audit_targets_inner(
    targets: &[ConcreteTarget],
    policy: &AuditPolicy,
    budget: &mut AttackBudget,
    owner_key_validation: bool,
) -> ConcreteAuditReport {
    let mut target_reports = Vec::new();
    // Batch-GCD across all RSA-key moduli supplied in one invocation.
    let rsa_indices: Vec<(usize, BigInt)> = targets
        .iter()
        .enumerate()
        .filter_map(|(i, t)| match t {
            ConcreteTarget::RsaKey(k) if k.n > BigInt::one() && k.e > BigInt::one() => {
                Some((i, k.n.clone()))
            }
            _ => None,
        })
        .collect();
    let mut batch_witnesses: Vec<(usize, AttackWitness, CheckResult)> = Vec::new();
    let mut batch_warnings: Vec<(usize, CheckResult, DiagnosticEnvelope)> = Vec::new();
    let mut batch_gcd_ran = false;
    let mut batch_gcd_skipped_budget = false;
    if rsa_indices.len() >= 2 {
        let gcd_cost = (rsa_indices.len().saturating_mul(16).max(1)) as u64;
        if budget.charge(gcd_cost) {
            batch_gcd_ran = true;
            let moduli: Vec<BigInt> = rsa_indices.iter().map(|(_, n)| n.clone()).collect();
            let shared = batch_gcd_shared_factors(&moduli);
            for (pos, g_opt) in shared.into_iter().enumerate() {
                let (idx, n) = &rsa_indices[pos];
                if let Some(p) = g_opt {
                    if p > BigInt::one() && &p < n {
                        let q = n / &p;
                        if &p * &q == *n {
                            let name = targets[*idx].target_name(&format!("target[{idx}]"));
                            let summary = format!(
                                "Shared RSA prime recovered across targets for `{name}`"
                            );
                            let w = build_witness(
                                "BRK-RSA-GCD",
                                "KeyRecovery",
                                &name,
                                &summary,
                                format!("shared_p=0x{:x}, q=0x{:x}", p, q),
                                vec![
                                    "computed remainder-tree batch-GCD against other supplied targets"
                                        .to_string(),
                                    "verified shared factor * cofactor == n".to_string(),
                                ],
                                rsa_repair(),
                            );
                            let check = CheckResult::broken(
                                "RSA cross-target batch-GCD",
                                "BRK-RSA-GCD",
                                &summary,
                            );
                            batch_witnesses.push((*idx, w, check));
                        }
                    } else if &p == n && *n > BigInt::one() {
                        let name = targets[*idx].target_name(&format!("target[{idx}]"));
                        let summary = format!(
                            "Duplicate or dividing RSA modulus detected across targets for `{name}` (not a factoring/key-recovery break: gcd(n_i, n_j) == n_i)"
                        );
                        let check = CheckResult::warning(
                            "RSA cross-target batch-GCD",
                            "W_KEY_RSA_DUPLICATE",
                            &summary,
                        );
                        let diag = warning_diagnostic(
                            "W_KEY_RSA_DUPLICATE",
                            &summary,
                            &rsa_repair(),
                        );
                        batch_warnings.push((*idx, check, diag));
                    }
                }
            }
        } else {
            batch_gcd_skipped_budget = true;
        }
    }

    for (i, target) in targets.iter().enumerate() {
        let mut rep = audit_one(target, policy, budget, &format!("target[{i}]"), owner_key_validation);
        if matches!(target, ConcreteTarget::RsaKey(_)) {
            if batch_gcd_ran && !rep.horizon.searched_attacks.iter().any(|s| s.contains("cross-target batch-GCD")) {
                rep.horizon
                    .searched_attacks
                    .push("RSA cross-target batch-GCD".to_string());
            } else if batch_gcd_skipped_budget {
                if !rep.horizon.horizon_bounds.is_empty() {
                    rep.horizon.horizon_bounds.push_str("; ");
                }
                rep.horizon
                    .horizon_bounds
                    .push_str("RSA cross-target batch-GCD skipped: budget exhausted");
                rep.checks.push(CheckResult::skipped(
                    "RSA cross-target batch-GCD",
                    "attack budget exhausted",
                ));
            }
        }
        for (idx, w, check) in &batch_witnesses {
            if *idx == i {
                rep.witnesses.push(w.clone());
                rep.checks.push(check.clone());
                rep.horizon.verdict_label = ATTACK_FOUND_VERDICT_LABEL.to_string();
            }
        }
        for (idx, check, diag) in &batch_warnings {
            if *idx == i {
                rep.checks.push(check.clone());
                rep.diagnostics.push(diag.clone());
            }
        }
        if !rep.has_broken() && rep.has_skipped() {
            rep.horizon.verdict_label = "INCONCLUSIVE (CHECKS SKIPPED)".to_string();
        }
        target_reports.push(rep);
    }

    let mut witnesses = Vec::new();
    let mut diagnostics = Vec::new();
    let mut searched = Vec::new();
    let mut unmodeled = Vec::new();
    let mut bounds = Vec::new();
    for rep in &target_reports {
        witnesses.extend(rep.witnesses.clone());
        diagnostics.extend(rep.diagnostics.clone());
        for w in &rep.witnesses {
            if !diagnostics
                .iter()
                .any(|d| d.code == w.diagnostic.code && d.message == w.diagnostic.message)
            {
                diagnostics.push(w.diagnostic.clone());
            }
        }
        for s in &rep.horizon.searched_attacks {
            if !searched.contains(s) {
                searched.push(s.clone());
            }
        }
        for u in &rep.horizon.unmodeled_classes {
            if !unmodeled.contains(u) {
                unmodeled.push(u.clone());
            }
        }
        if !rep.horizon.horizon_bounds.is_empty() {
            bounds.push(format!("{}: {}", rep.target_name, rep.horizon.horizon_bounds));
        }
    }
    let has_witness = !witnesses.is_empty();
    let has_warning = diagnostics.iter().any(|d| d.verdict_impact == OvenVerdict::BurntWeak);
    let has_skipped = target_reports.iter().any(TargetAuditReport::has_skipped);
    let verdict = if has_witness {
        OvenVerdict::Burnt
    } else if has_warning {
        OvenVerdict::BurntWeak
    } else if has_skipped {
        OvenVerdict::Underbaked
    } else {
        OvenVerdict::Baked
    };
    let mut horizon = horizon_for(searched, bounds, unmodeled, has_witness);
    if !has_witness && has_skipped {
        horizon.verdict_label = "INCONCLUSIVE (CHECKS SKIPPED)".to_string();
    }
    ConcreteAuditReport {
        verdict,
        targets: target_reports,
        witnesses,
        diagnostics,
        horizon,
        selection: None,
    }
}

// ---------------------------------------------------------------------------
// Deterministic secure-key selection
// ---------------------------------------------------------------------------

fn candidate_strength_bits(target: &ConcreteTarget) -> Option<u32> {
    match target {
        ConcreteTarget::RsaKey(t)
            if t.n > BigInt::one()
                && t.e > BigInt::one()
                && !is_probable_prime(&t.n)
                && find_perfect_power(&t.n).is_none() =>
        {
            Some(t.n.bits() as u32)
        }
        ConcreteTarget::DiscreteLog(t)
            if t.p > BigInt::one()
                && t.p.is_odd()
                && is_probable_prime(&t.p)
                && {
                    let g = mod_norm(&t.g, &t.p);
                    !g.is_zero()
                        && g.gcd(&t.p).is_one()
                        && t.order.as_ref().is_none_or(|o| {
                            *o > BigInt::one()
                                && ((&t.p - BigInt::one()) % o).is_zero()
                                && g.modpow(o, &t.p).is_one()
                        })
                } =>
        {
            Some(t.p.bits() as u32)
        }
        ConcreteTarget::EcdsaHnp(t)
            if t.curve_order_q > BigInt::one() && is_probable_prime(&t.curve_order_q) =>
        {
            Some(t.curve_order_q.bits() as u32)
        }
        _ => None,
    }
}

fn candidate_kind_label(target: &ConcreteTarget) -> &'static str {
    match target {
        ConcreteTarget::RsaKey(_) => "RSA",
        ConcreteTarget::DiscreteLog(_) => "DLP",
        ConcreteTarget::EcdsaHnp(_) => "ECDSA/Schnorr",
        ConcreteTarget::SmallLwe(_) => "LWE",
        ConcreteTarget::CustomSBox(_) => "S-box",
        ConcreteTarget::RsaBroadcast(_) => "RSA broadcast",
        ConcreteTarget::RsaCommonModulus(_) => "RSA common modulus",
        ConcreteTarget::RsaModuli(_) => "RSA moduli",
    }
}

fn select_recommendations(policy: &AuditPolicy) -> Vec<String> {
    vec![
        format!(
            "For RSA, generate an independent-prime modulus of at least {} bits (3072-bit recommended for long-term 128-bit security) with e = 65537, never reuse primes, and keep d > N^0.292.",
            policy.min_rsa_bits
        ),
        format!(
            "For ECDSA/Schnorr, use a standardized prime-order curve with order >= {} bits (e.g. P-256/P-384), fresh full-width nonces (RFC 6979), and never expose nonce bits.",
            policy.min_ec_order_bits
        ),
        "Reject any key whose private/CRT components fail n=p*q, e*d=1 mod lcm(p-1,q-1), dp/dq/qinv, or CRT decryption round-trip checks.".to_string(),
    ]
}

/// Audit a set of candidate keys together and deterministically select the
/// strongest eligible key. Selection is an *acceptance within policy & model*
/// decision, never a proof of security.
pub fn select_key(
    candidates: &[KeyCandidate],
    policy: &SelectionPolicy,
    budget: &mut AttackBudget,
) -> (ConcreteAuditReport, KeySelectionReport) {
    let targets: Vec<ConcreteTarget> = candidates.iter().map(|c| c.target.clone()).collect();
    let mut report = audit_targets_inner(&targets, &policy.audit, budget, true);
    let mut eligible: Vec<(usize, u32)> = Vec::new();
    let mut rejected = Vec::new();
    for (i, cand) in candidates.iter().enumerate() {
        let rep = &report.targets[i];
        let mut reasons = Vec::new();
        if rep.has_broken() {
            reasons.push(format!(
                "verified break(s): {}",
                rep.witnesses
                    .iter()
                    .map(|w| w.attack_id.clone())
                    .collect::<Vec<_>>()
                    .join(", ")
            ));
        }
        for check in &rep.checks {
            match &check.status {
                CheckStatus::Warning { code } => {
                    reasons.push(format!("{code}: {}", check.detail));
                }
                CheckStatus::Skipped { reason }
                    if check.name.contains("sanity") || check.name.contains("validation") =>
                {
                    reasons.push(format!("structural validation skipped ({}): {reason}", check.name));
                }
                _ => {}
            }
        }
        if !rep.checks.iter().any(|c| matches!(c.status, CheckStatus::Passed)) {
            reasons.push("no completed passing security check".to_string());
        }
        let strength = candidate_strength_bits(&cand.target);
        if strength.is_none() {
            reasons.push(format!(
                "{} is not a valid key-selection target (use valid RSA/DLP/ECDSA key targets with parameters > 1)",
                candidate_kind_label(&cand.target)
            ));
        }
        if !reasons.is_empty() {
            rejected.push(SelectionRejection {
                id: cand.id.clone(),
                reasons,
            });
        } else if let Some(bits) = strength {
            eligible.push((i, bits));
        }
    }
    // Deterministic ranking: strongest parameter size first, then stable label/id.
    eligible.sort_by(|a, b| {
        b.1.cmp(&a.1)
            .then_with(|| candidates[a.0].id.cmp(&candidates[b.0].id))
    });
    let eligible_ids: Vec<String> = eligible
        .iter()
        .map(|(i, _)| candidates[*i].id.clone())
        .collect();
    let selected = eligible.first().map(|(i, _)| candidates[*i].id.clone());
    let selected_target_kind = eligible
        .first()
        .map(|(i, _)| candidate_kind_label(&candidates[*i].target).to_string());
    let rationale = match eligible.first() {
        Some((i, bits)) => format!(
            "Selected `{}` ({}): no verified break, meets policy, strongest audited parameter size ({} bits). Accepted within policy and model only; never a proof of security.",
            candidates[*i].id,
            candidate_kind_label(&candidates[*i].target),
            bits
        ),
        None => format!(
            "No candidate passed policy + verified-attack checks ({} rejected).",
            rejected.len()
        ),
    };
    let selection = KeySelectionReport {
        selected,
        selected_target_kind,
        eligible: eligible_ids,
        rejected,
        rationale,
        recommendations: if eligible.is_empty() {
            select_recommendations(&policy.audit)
        } else {
            Vec::new()
        },
    };
    report.selection = Some(selection.clone());
    (report, selection)
}

/// Load candidates from either a JSON array of `KeyCandidate`, a
/// `{ "candidates": [...] }` object, or a single `ConcreteTarget`.
pub fn parse_candidates_json(raw: &str) -> Result<Vec<KeyCandidate>, String> {
    let value: JsonValue = serde_json::from_str(raw).map_err(|e| format!("invalid JSON: {e}"))?;
    if let Some(arr) = value.get("candidates").and_then(|v| v.as_array()) {
        let mut out = Vec::new();
        for (i, item) in arr.iter().enumerate() {
            if item.get("target").is_some() {
                let cand: KeyCandidate = serde_json::from_value(item.clone())
                    .map_err(|e| format!("candidate[{i}]: {e}"))?;
                out.push(cand);
            } else {
                let target: ConcreteTarget = serde_json::from_value(item.clone())
                    .map_err(|e| format!("candidate[{i}]: {e}"))?;
                out.push(KeyCandidate {
                    id: target.target_name(&format!("candidate-{i}")),
                    target,
                });
            }
        }
        return Ok(out);
    }
    if value.is_array() {
        let mut out = Vec::new();
        for (i, item) in value.as_array().unwrap().iter().enumerate() {
            if item.get("target").is_some() {
                let cand: KeyCandidate = serde_json::from_value(item.clone())
                    .map_err(|e| format!("candidate[{i}]: {e}"))?;
                out.push(cand);
            } else {
                let target: ConcreteTarget = serde_json::from_value(item.clone())
                    .map_err(|e| format!("candidate[{i}]: {e}"))?;
                out.push(KeyCandidate {
                    id: target.target_name(&format!("candidate-{i}")),
                    target,
                });
            }
        }
        return Ok(out);
    }
    // Single target object.
    let target: ConcreteTarget =
        serde_json::from_value(value).map_err(|e| format!("target JSON: {e}"))?;
    Ok(vec![KeyCandidate {
        id: target.target_name("target"),
        target,
    }])
}

/// Parse a single target JSON or `{ "targets": [...] }` list.
pub fn parse_targets_json(raw: &str) -> Result<Vec<ConcreteTarget>, String> {
    let value: JsonValue = serde_json::from_str(raw).map_err(|e| format!("invalid JSON: {e}"))?;
    if let Some(arr) = value.get("targets").and_then(|v| v.as_array()) {
        let mut out = Vec::new();
        for (i, item) in arr.iter().enumerate() {
            let target: ConcreteTarget = serde_json::from_value(item.clone())
                .map_err(|e| format!("targets[{i}]: {e}"))?;
            out.push(target);
        }
        return Ok(out);
    }
    if value.is_array() {
        let mut out = Vec::new();
        for (i, item) in value.as_array().unwrap().iter().enumerate() {
            let target: ConcreteTarget = serde_json::from_value(item.clone())
                .map_err(|e| format!("targets[{i}]: {e}"))?;
            out.push(target);
        }
        return Ok(out);
    }
    // Accept candidates-shaped object by extracting targets.
    if value.get("candidates").is_some() {
        let candidates = parse_candidates_json(raw)?;
        return Ok(candidates.into_iter().map(|c| c.target).collect());
    }
    let target: ConcreteTarget =
        serde_json::from_value(value).map_err(|e| format!("target JSON: {e}"))?;
    Ok(vec![target])
}

/// Apply `--param key=value` overrides strictly to a target. Unknown keys are
/// rejected so typos cannot silently fail to change a key parameter.
pub fn apply_target_params(
    target: &mut ConcreteTarget,
    params: &BTreeMap<String, String>,
) -> Result<(), String> {
    if params.is_empty() {
        return Ok(());
    }
    let mut remaining: BTreeSet<String> = params.keys().cloned().collect();
    fn assign_big(
        params: &BTreeMap<String, String>,
        remaining: &mut BTreeSet<String>,
        key: &str,
        slot: &mut BigInt,
    ) -> Result<(), String> {
        if let Some(raw) = params.get(key) {
            *slot = parse_bigint(raw)?;
            remaining.remove(key);
        }
        Ok(())
    }
    fn assign_opt_big(
        params: &BTreeMap<String, String>,
        remaining: &mut BTreeSet<String>,
        key: &str,
        slot: &mut Option<BigInt>,
    ) -> Result<(), String> {
        if let Some(raw) = params.get(key) {
            *slot = Some(parse_bigint(raw)?);
            remaining.remove(key);
        }
        Ok(())
    }
    fn assign_opt_usize(
        params: &BTreeMap<String, String>,
        remaining: &mut BTreeSet<String>,
        key: &str,
        slot: &mut Option<usize>,
    ) -> Result<(), String> {
        if let Some(raw) = params.get(key) {
            let v = raw
                .trim()
                .parse::<usize>()
                .map_err(|e| format!("invalid usize for `{key}`: {e}"))?;
            *slot = Some(v);
            remaining.remove(key);
        }
        Ok(())
    }
    match target {
        ConcreteTarget::RsaKey(t) => {
            assign_big(params, &mut remaining, "n", &mut t.n)?;
            assign_big(params, &mut remaining, "e", &mut t.e)?;
            assign_opt_big(params, &mut remaining, "c", &mut t.c)?;
            assign_opt_big(params, &mut remaining, "p", &mut t.p)?;
            assign_opt_big(params, &mut remaining, "q", &mut t.q)?;
            assign_opt_big(params, &mut remaining, "d", &mut t.d)?;
            assign_opt_big(params, &mut remaining, "dp", &mut t.dp)?;
            assign_opt_big(params, &mut remaining, "dq", &mut t.dq)?;
            assign_opt_big(params, &mut remaining, "qinv", &mut t.qinv)?;
            assign_opt_big(params, &mut remaining, "faulty_signature", &mut t.faulty_signature)?;
            assign_opt_big(params, &mut remaining, "signature", &mut t.signature)?;
            assign_opt_big(params, &mut remaining, "message", &mut t.message)?;
            assign_opt_big(params, &mut remaining, "related_c", &mut t.related_c)?;
            assign_opt_big(params, &mut remaining, "related_delta", &mut t.related_delta)?;
            assign_opt_usize(params, &mut remaining, "pad_bits", &mut t.pad_bits)?;
            assign_opt_big(params, &mut remaining, "message_prefix", &mut t.message_prefix)?;
            assign_opt_usize(
                params,
                &mut remaining,
                "message_prefix_shift",
                &mut t.message_prefix_shift,
            )?;
            if params.contains_key("primes") && params.contains_key("factors") {
                return Err(
                    "ambiguous parameters: specify only one of `primes` and `factors` for rsa_key"
                        .to_string(),
                );
            }
            for key in ["primes", "factors"] {
                if let Some(raw) = params.get(key) {
                    t.primes = raw
                        .split(',')
                        .map(parse_bigint)
                        .collect::<Result<Vec<_>, _>>()?;
                    remaining.remove(key);
                    break;
                }
            }
        }
        ConcreteTarget::RsaBroadcast(t) => {
            if let Some(raw) = params.get("e") {
                t.e = raw
                    .trim()
                    .parse::<u32>()
                    .map_err(|e| format!("invalid u32 for `e`: {e}"))?;
                remaining.remove("e");
            }
        }
        ConcreteTarget::RsaCommonModulus(t) => {
            assign_big(params, &mut remaining, "n", &mut t.n)?;
            assign_big(params, &mut remaining, "c1", &mut t.c1)?;
            assign_big(params, &mut remaining, "e1", &mut t.e1)?;
            assign_big(params, &mut remaining, "c2", &mut t.c2)?;
            assign_big(params, &mut remaining, "e2", &mut t.e2)?;
        }
        ConcreteTarget::RsaModuli(t) => {
            if let Some(raw) = params.get("moduli") {
                t.moduli = raw
                    .split(',')
                    .map(parse_bigint)
                    .collect::<Result<Vec<_>, _>>()?;
                remaining.remove("moduli");
            }
        }
        ConcreteTarget::DiscreteLog(t) => {
            assign_big(params, &mut remaining, "g", &mut t.g)?;
            assign_big(params, &mut remaining, "h", &mut t.h)?;
            assign_big(params, &mut remaining, "p", &mut t.p)?;
            assign_opt_big(params, &mut remaining, "order", &mut t.order)?;
            if let Some(raw) = params.get("order_bound") {
                t.order_bound = Some(
                    raw.trim()
                        .parse::<u64>()
                        .map_err(|e| format!("invalid u64 for `order_bound`: {e}"))?,
                );
                remaining.remove("order_bound");
            }
        }
        ConcreteTarget::EcdsaHnp(t) => {
            if params.contains_key("curve_order_q") && params.contains_key("q") {
                return Err(
                    "ambiguous parameters: specify only one of `curve_order_q` and `q` for ecdsa_hnp"
                        .to_string(),
                );
            }
            assign_big(params, &mut remaining, "curve_order_q", &mut t.curve_order_q)?;
            assign_big(params, &mut remaining, "q", &mut t.curve_order_q)?;
            assign_opt_usize(params, &mut remaining, "leaked_msb_bits", &mut t.leaked_msb_bits)?;
            assign_opt_usize(params, &mut remaining, "leaked_lsb_bits", &mut t.leaked_lsb_bits)?;
            assign_opt_usize(params, &mut remaining, "bkz_block_size", &mut t.bkz_block_size)?;
        }
        ConcreteTarget::SmallLwe(t) => {
            assign_big(params, &mut remaining, "q", &mut t.q)?;
            assign_opt_big(params, &mut remaining, "error_bound", &mut t.error_bound)?;
            assign_opt_big(params, &mut remaining, "secret_bound", &mut t.secret_bound)?;
            assign_opt_usize(params, &mut remaining, "block_size", &mut t.block_size)?;
        }
        ConcreteTarget::CustomSBox(t) => {
            if let Some(raw) = params.get("table") {
                t.table = raw
                    .split(',')
                    .map(|s| {
                        let t = s.trim();
                        let v = if let Some(h) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
                            u16::from_str_radix(h, 16)
                        } else {
                            t.parse::<u16>()
                        }
                        .map_err(|e| format!("invalid S-box table entry `{s}`: {e}"))?;
                        u8::try_from(v).map_err(|_| format!("S-box entry {v} > 255"))
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                remaining.remove("table");
            }
            assign_opt_usize(params, &mut remaining, "rounds", &mut t.rounds)?;
            assign_opt_usize(params, &mut remaining, "branch_number", &mut t.branch_number)?;
        }
    }
    if !remaining.is_empty() {
        return Err(format!(
            "unknown --param key(s) for {}: {}",
            target.kind_name(),
            remaining.into_iter().collect::<Vec<_>>().join(", ")
        ));
    }
    Ok(())
}

#[cfg(test)]
mod verdict_serde_tests {
    use super::*;

    fn sample_report(verdict: OvenVerdict) -> ConcreteAuditReport {
        ConcreteAuditReport {
            verdict,
            targets: Vec::new(),
            witnesses: Vec::new(),
            diagnostics: Vec::new(),
            horizon: horizon_for(Vec::new(), Vec::new(), Vec::new(), false),
            selection: None,
        }
    }

    #[test]
    fn concrete_audit_report_serializes_baked_as_no_attack_found() {
        let baked_json =
            serde_json::to_value(sample_report(OvenVerdict::Baked)).expect("serialize Baked");
        assert_eq!(baked_json["verdict"], "NoAttackFound");
        let roundtrip: ConcreteAuditReport =
            serde_json::from_value(baked_json).expect("deserialize NoAttackFound");
        assert_eq!(roundtrip.verdict, OvenVerdict::Baked);

        let burnt_json =
            serde_json::to_value(sample_report(OvenVerdict::Burnt)).expect("serialize Burnt");
        assert_eq!(burnt_json["verdict"], "Burnt");
        let burnt_rt: ConcreteAuditReport =
            serde_json::from_value(burnt_json).expect("deserialize Burnt");
        assert_eq!(burnt_rt.verdict, OvenVerdict::Burnt);

        let weak_json = serde_json::to_value(sample_report(OvenVerdict::BurntWeak))
            .expect("serialize BurntWeak");
        assert_eq!(weak_json["verdict"], "BurntWeak");
        let weak_rt: ConcreteAuditReport =
            serde_json::from_value(weak_json).expect("deserialize BurntWeak");
        assert_eq!(weak_rt.verdict, OvenVerdict::BurntWeak);
    }
}
