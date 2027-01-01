#![forbid(unsafe_code)]

//! Concrete, pure-Rust, `wasm32`-compatible implementations of:
//! 1. `RSA_OAEP` (`std.pk.RSA_OAEP`) — RFC 8017 §7.1 RSAES-OAEP with SHA-256 & MGF1-SHA256.
//! 2. `RSA_PSS` (`std.pk.RSA_PSS`) — RFC 8017 §8.1 / §9.1 RSASSA-PSS with SHA-256 & MGF1-SHA256.
//! 3. `SPECK` (`std.crypto.SPECK`) — Beaulieu et al. (NSA 2013) ARX block cipher
//!    (SPECK-32/64, SPECK-64/128, SPECK-128/128).
//! 4. `Ascon` (`std.crypto.Ascon`) — NIST SP 800-232 Ascon-AEAD128 & Ascon-Hash256.

mod ascon;
mod dispatch;
mod namespaces;
mod rsa_keys;
mod rsa_schemes;
mod speck;

use crate::value::Value;

pub use ascon::{ascon_aead128_decrypt, ascon_aead128_encrypt, ascon_hash256};
pub use dispatch::call;
pub use namespaces::{ascon_namespace, rsa_oaep_namespace, rsa_pss_namespace, speck_namespace};
pub use rsa_keys::{rsa_keygen, rsa_keygen_checked};
pub use rsa_schemes::{mgf1_sha256, rsa_oaep_encrypt_with_seed};
pub use speck::{
    speck_128_128_decrypt, speck_128_128_encrypt, speck_32_64_decrypt, speck_32_64_encrypt,
    speck_64_128_decrypt, speck_64_128_encrypt, speck32_round,
};

#[inline]
pub(super) fn ct_eq_u8(a: u8, b: u8) -> u8 {
    let x = (a ^ b) as u16;
    (((x.wrapping_sub(1)) >> 8) & 1) as u8
}

#[inline]
pub(super) fn ct_eq_slice(a: &[u8], b: &[u8]) -> u8 {
    if a.len() != b.len() {
        return 0;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    ct_eq_u8(diff, 0)
}

pub(super) fn find_named<'a>(named_args: &'a [(String, Value)], key: &str) -> Option<&'a Value> {
    named_args.iter().find(|(k, _)| k == key).map(|(_, v)| v)
}
