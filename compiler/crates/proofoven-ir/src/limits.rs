//! Shared soundness limits used by more than one analysis crate.
//!
//! Spec 16 §I D3 (decided 2026-12-29): the generic exhaustive key-search
//! detector enumerates keyspaces up to 2^24 keys (wall-clock capped). Above
//! that, a keyspace below the security parameter is reported as
//! `W_SMALL_KEYSPACE`, and the bit-security estimator caps the estimate at
//! `log2|K|`. The estimator and the attack engine must both use this constant.

/// log2 of the largest keyspace the generic brute-force detector enumerates.
pub const BRUTE_FORCE_MAX_KEYS_LOG2: u32 = 24;

/// Largest keyspace (number of keys) the generic brute-force detector enumerates.
pub const BRUTE_FORCE_MAX_KEYS: u128 = 1u128 << BRUTE_FORCE_MAX_KEYS_LOG2;
