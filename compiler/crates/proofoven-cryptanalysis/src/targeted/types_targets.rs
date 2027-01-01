//! Concrete target data model for Mode-B cryptanalysis.

use super::{bigint_json, bigint_opt, bigint_vec, bigint_vec_vec};
use num_bigint::BigInt;
use serde::{Deserialize, Serialize};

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

