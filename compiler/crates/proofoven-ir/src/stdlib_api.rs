//! Canonical Step 8b stdlib API metadata (STD-25, STD-28).
//!
//! This module is the single machine-readable table for secret-key argument order
//! normalization and deprecated stdlib aliases. It is consumed by both the static
//! checker (`proofoven-ir::typecheck`) and runtime dispatch (`proofoven-eval`).

/// How positional arguments are handled during the Step 8b deprecation release.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ArgOrderMode {
    /// Reordered parameters share a runtime type (or cannot be disambiguated):
    /// positional calls are an error during the deprecation release; named arguments work.
    AmbiguousPositional,
    /// Canonical key-first positional order works silently; legacy orders are accepted
    /// behind `W_DEPRECATED_ARG_ORDER` when their argument types differ.
    LegacyShim,
    /// Already key-first (or otherwise unchanged); positional and named calls work.
    PreferredKeyFirst,
}

/// Canonical argument metadata for a stdlib secret-key API.
#[derive(Debug, Clone, Copy)]
pub struct StdlibArgOrderSpec {
    /// Canonical dotted builtin/method name, e.g. `AES128.encrypt`.
    pub canonical: &'static str,
    /// Canonical key-first parameter order (names).
    pub params: &'static [&'static str],
    /// Parameter order implemented before Step 8b (used by the codemod to preserve
    /// the current meaning of positional call sites).
    pub current_params: &'static [&'static str],
    /// Deprecation-release positional handling mode.
    pub mode: ArgOrderMode,
    /// Accepted named-argument aliases (alias -> canonical parameter name).
    pub named_aliases: &'static [(&'static str, &'static str)],
}

const AES128_ENCRYPT: StdlibArgOrderSpec = StdlibArgOrderSpec {
    canonical: "AES128.encrypt",
    params: &["key", "pt"],
    current_params: &["pt", "key"],
    mode: ArgOrderMode::AmbiguousPositional,
    named_aliases: &[],
};
const AES128_DECRYPT: StdlibArgOrderSpec = StdlibArgOrderSpec {
    canonical: "AES128.decrypt",
    params: &["key", "ct"],
    current_params: &["ct", "key"],
    mode: ArgOrderMode::AmbiguousPositional,
    named_aliases: &[],
};
const AES256_ENCRYPT: StdlibArgOrderSpec = StdlibArgOrderSpec {
    canonical: "AES256.encrypt",
    params: &["key", "pt"],
    current_params: &["pt", "key"],
    mode: ArgOrderMode::AmbiguousPositional,
    named_aliases: &[],
};
const AES256_DECRYPT: StdlibArgOrderSpec = StdlibArgOrderSpec {
    canonical: "AES256.decrypt",
    params: &["key", "ct"],
    current_params: &["ct", "key"],
    mode: ArgOrderMode::AmbiguousPositional,
    named_aliases: &[],
};
const AES128_TRACE: StdlibArgOrderSpec = StdlibArgOrderSpec {
    canonical: "AES128_trace",
    params: &["key", "pt"],
    current_params: &["pt", "key"],
    mode: ArgOrderMode::AmbiguousPositional,
    named_aliases: &[],
};

const AES_CTR_ENCRYPT: StdlibArgOrderSpec = StdlibArgOrderSpec {
    canonical: "AES_CTR.encrypt",
    params: &["key", "iv", "data"],
    current_params: &["data", "key", "iv"],
    mode: ArgOrderMode::AmbiguousPositional,
    named_aliases: &[("pt", "data")],
};
const AES_CTR_DECRYPT: StdlibArgOrderSpec = StdlibArgOrderSpec {
    canonical: "AES_CTR.decrypt",
    params: &["key", "iv", "data"],
    current_params: &["data", "key", "iv"],
    mode: ArgOrderMode::AmbiguousPositional,
    named_aliases: &[("ct", "data")],
};
const AES_CFB_ENCRYPT: StdlibArgOrderSpec = StdlibArgOrderSpec {
    canonical: "AES_CFB.encrypt",
    params: &["key", "iv", "data"],
    current_params: &["data", "key", "iv"],
    mode: ArgOrderMode::AmbiguousPositional,
    named_aliases: &[("pt", "data")],
};
const AES_CFB_DECRYPT: StdlibArgOrderSpec = StdlibArgOrderSpec {
    canonical: "AES_CFB.decrypt",
    params: &["key", "iv", "data"],
    current_params: &["data", "key", "iv"],
    mode: ArgOrderMode::AmbiguousPositional,
    named_aliases: &[("ct", "data")],
};
const AES_OFB_ENCRYPT: StdlibArgOrderSpec = StdlibArgOrderSpec {
    canonical: "AES_OFB.encrypt",
    params: &["key", "iv", "data"],
    current_params: &["data", "key", "iv"],
    mode: ArgOrderMode::AmbiguousPositional,
    named_aliases: &[("pt", "data")],
};
const AES_OFB_DECRYPT: StdlibArgOrderSpec = StdlibArgOrderSpec {
    canonical: "AES_OFB.decrypt",
    params: &["key", "iv", "data"],
    current_params: &["data", "key", "iv"],
    mode: ArgOrderMode::AmbiguousPositional,
    named_aliases: &[("ct", "data")],
};

const SPECK_ENCRYPT: StdlibArgOrderSpec = StdlibArgOrderSpec {
    canonical: "SPECK.encrypt",
    params: &["key", "pt"],
    current_params: &["key", "pt"],
    mode: ArgOrderMode::AmbiguousPositional,
    named_aliases: &[],
};
const SPECK_DECRYPT: StdlibArgOrderSpec = StdlibArgOrderSpec {
    canonical: "SPECK.decrypt",
    params: &["key", "ct"],
    current_params: &["key", "ct"],
    mode: ArgOrderMode::AmbiguousPositional,
    named_aliases: &[],
};
const SPECK_ENCRYPT_32_64: StdlibArgOrderSpec = StdlibArgOrderSpec {
    canonical: "SPECK.encrypt_32_64",
    params: &["key", "pt"],
    current_params: &["key", "pt"],
    mode: ArgOrderMode::AmbiguousPositional,
    named_aliases: &[],
};
const SPECK_DECRYPT_32_64: StdlibArgOrderSpec = StdlibArgOrderSpec {
    canonical: "SPECK.decrypt_32_64",
    params: &["key", "ct"],
    current_params: &["key", "ct"],
    mode: ArgOrderMode::AmbiguousPositional,
    named_aliases: &[],
};
const SPECK_ENCRYPT_64_128: StdlibArgOrderSpec = StdlibArgOrderSpec {
    canonical: "SPECK.encrypt_64_128",
    params: &["key", "pt"],
    current_params: &["key", "pt"],
    mode: ArgOrderMode::AmbiguousPositional,
    named_aliases: &[],
};
const SPECK_DECRYPT_64_128: StdlibArgOrderSpec = StdlibArgOrderSpec {
    canonical: "SPECK.decrypt_64_128",
    params: &["key", "ct"],
    current_params: &["key", "ct"],
    mode: ArgOrderMode::AmbiguousPositional,
    named_aliases: &[],
};
const SPECK_ENCRYPT_128_128: StdlibArgOrderSpec = StdlibArgOrderSpec {
    canonical: "SPECK.encrypt_128_128",
    params: &["key", "pt"],
    current_params: &["key", "pt"],
    mode: ArgOrderMode::AmbiguousPositional,
    named_aliases: &[],
};
const SPECK_DECRYPT_128_128: StdlibArgOrderSpec = StdlibArgOrderSpec {
    canonical: "SPECK.decrypt_128_128",
    params: &["key", "ct"],
    current_params: &["key", "ct"],
    mode: ArgOrderMode::AmbiguousPositional,
    named_aliases: &[],
};

const AES_CMAC_MAC: StdlibArgOrderSpec = StdlibArgOrderSpec {
    canonical: "AES_CMAC.mac",
    params: &["key", "msg"],
    current_params: &["key", "msg"],
    mode: ArgOrderMode::AmbiguousPositional,
    named_aliases: &[],
};
const AES_CMAC_VERIFY: StdlibArgOrderSpec = StdlibArgOrderSpec {
    canonical: "AES_CMAC.verify",
    params: &["key", "msg", "tag"],
    current_params: &["key", "msg", "tag"],
    mode: ArgOrderMode::AmbiguousPositional,
    named_aliases: &[],
};

const AES_GCM_ENCRYPT: StdlibArgOrderSpec = StdlibArgOrderSpec {
    canonical: "AES_GCM.encrypt",
    params: &["key", "nonce", "aad", "pt"],
    current_params: &["key", "nonce", "aad", "pt"],
    mode: ArgOrderMode::PreferredKeyFirst,
    named_aliases: &[],
};
const AES_GCM_DECRYPT: StdlibArgOrderSpec = StdlibArgOrderSpec {
    canonical: "AES_GCM.decrypt",
    params: &["key", "nonce", "aad", "ct", "tag"],
    current_params: &["key", "nonce", "aad", "ct", "tag"],
    mode: ArgOrderMode::PreferredKeyFirst,
    named_aliases: &[],
};
const CHACHA20_ENCRYPT: StdlibArgOrderSpec = StdlibArgOrderSpec {
    canonical: "ChaCha20.encrypt",
    params: &["key", "nonce", "counter", "data"],
    current_params: &["key", "nonce", "counter", "data"],
    mode: ArgOrderMode::PreferredKeyFirst,
    named_aliases: &[("pt", "data"), ("ct", "data")],
};
const CHACHA20_DECRYPT: StdlibArgOrderSpec = StdlibArgOrderSpec {
    canonical: "ChaCha20.decrypt",
    params: &["key", "nonce", "counter", "data"],
    current_params: &["key", "nonce", "counter", "data"],
    mode: ArgOrderMode::PreferredKeyFirst,
    named_aliases: &[("pt", "data"), ("ct", "data")],
};
const CHACHA20_POLY1305_ENCRYPT: StdlibArgOrderSpec = StdlibArgOrderSpec {
    canonical: "ChaCha20_Poly1305.encrypt",
    params: &["key", "nonce", "aad", "pt"],
    current_params: &["key", "nonce", "aad", "pt"],
    mode: ArgOrderMode::PreferredKeyFirst,
    named_aliases: &[],
};
const CHACHA20_POLY1305_DECRYPT: StdlibArgOrderSpec = StdlibArgOrderSpec {
    canonical: "ChaCha20_Poly1305.decrypt",
    params: &["key", "nonce", "aad", "ct", "tag"],
    current_params: &["key", "nonce", "aad", "ct", "tag"],
    mode: ArgOrderMode::PreferredKeyFirst,
    named_aliases: &[],
};
const ASCON_ENCRYPT: StdlibArgOrderSpec = StdlibArgOrderSpec {
    canonical: "Ascon.encrypt",
    params: &["key", "nonce", "aad", "pt"],
    current_params: &["key", "nonce", "aad", "pt"],
    mode: ArgOrderMode::PreferredKeyFirst,
    named_aliases: &[],
};
const ASCON_DECRYPT: StdlibArgOrderSpec = StdlibArgOrderSpec {
    canonical: "Ascon.decrypt",
    params: &["key", "nonce", "aad", "ct", "tag"],
    current_params: &["key", "nonce", "aad", "ct", "tag"],
    mode: ArgOrderMode::PreferredKeyFirst,
    named_aliases: &[],
};
const HMAC_SHA256: StdlibArgOrderSpec = StdlibArgOrderSpec {
    canonical: "HMAC_SHA256",
    params: &["key", "msg"],
    current_params: &["key", "msg"],
    mode: ArgOrderMode::PreferredKeyFirst,
    named_aliases: &[],
};

/// All secret-key stdlib APIs covered by Step 8b argument-order normalization.
pub const STDLIB_ARG_ORDER_SPECS: &[StdlibArgOrderSpec] = &[
    AES128_ENCRYPT,
    AES128_DECRYPT,
    AES256_ENCRYPT,
    AES256_DECRYPT,
    AES128_TRACE,
    AES_CTR_ENCRYPT,
    AES_CTR_DECRYPT,
    AES_CFB_ENCRYPT,
    AES_CFB_DECRYPT,
    AES_OFB_ENCRYPT,
    AES_OFB_DECRYPT,
    SPECK_ENCRYPT,
    SPECK_DECRYPT,
    SPECK_ENCRYPT_32_64,
    SPECK_DECRYPT_32_64,
    SPECK_ENCRYPT_64_128,
    SPECK_DECRYPT_64_128,
    SPECK_ENCRYPT_128_128,
    SPECK_DECRYPT_128_128,
    AES_CMAC_MAC,
    AES_CMAC_VERIFY,
    AES_GCM_ENCRYPT,
    AES_GCM_DECRYPT,
    CHACHA20_ENCRYPT,
    CHACHA20_DECRYPT,
    CHACHA20_POLY1305_ENCRYPT,
    CHACHA20_POLY1305_DECRYPT,
    ASCON_ENCRYPT,
    ASCON_DECRYPT,
    HMAC_SHA256,
];

/// Look up an argument-order spec by canonical builtin name.
pub fn lookup_arg_order(canonical: &str) -> Option<&'static StdlibArgOrderSpec> {
    STDLIB_ARG_ORDER_SPECS
        .iter()
        .find(|spec| spec.canonical == canonical)
}

/// Look up by `(owner, method)` pair (e.g. `AES128`, `encrypt`).
pub fn lookup_arg_order_owner_method(
    owner: &str,
    method: &str,
) -> Option<&'static StdlibArgOrderSpec> {
    STDLIB_ARG_ORDER_SPECS.iter().find(|spec| {
        let mut parts = spec.canonical.split('.');
        match (parts.next(), parts.next(), parts.next()) {
            (Some(o), Some(m), None) => o == owner && m == method,
            _ => false,
        }
    })
}

/// Resolve an accepted named-argument alias to its canonical parameter name.
pub fn canonical_named_param(spec: &StdlibArgOrderSpec, name: &str) -> Option<&'static str> {
    if let Some(p) = spec.params.iter().find(|p| **p == name) {
        return Some(*p);
    }
    spec.named_aliases
        .iter()
        .find(|(alias, _)| *alias == name)
        .map(|(_, canonical)| *canonical)
}

/// A deprecated stdlib alias entry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AliasKind {
    Global,
    NamespaceMember,
}

#[derive(Debug, Clone, Copy)]
pub struct StdlibAliasInfo {
    /// Deprecated alias spelling (dotted namespace path for members).
    pub alias: &'static str,
    /// Canonical replacement.
    pub canonical: &'static str,
    /// Whether using this alias emits a one-release deprecation warning.
    pub deprecated: bool,
    pub kind: AliasKind,
}

/// Single central table of stdlib aliases (STD-28). Deprecated entries warn for
/// one release before removal; aliases kept as stable facades set `deprecated: false`.
pub const STDLIB_ALIASES: &[StdlibAliasInfo] = &[
    StdlibAliasInfo {
        alias: "append",
        canonical: "push",
        deprecated: true,
        kind: AliasKind::Global,
    },
    StdlibAliasInfo {
        alias: "diff",
        canonical: "set_diff",
        deprecated: true,
        kind: AliasKind::Global,
    },
    StdlibAliasInfo {
        alias: "entropy",
        canonical: "shannon_entropy",
        deprecated: true,
        kind: AliasKind::Global,
    },
    StdlibAliasInfo {
        alias: "ROM",
        canonical: "RandomOracle",
        deprecated: true,
        kind: AliasKind::Global,
    },
    StdlibAliasInfo {
        alias: "PrimeOrderGroup",
        canonical: "P256",
        deprecated: true,
        kind: AliasKind::Global,
    },
    // STD-32: duplicated set operations; operators are canonical.
    StdlibAliasInfo {
        alias: "sym_diff",
        canonical: "xor",
        deprecated: true,
        kind: AliasKind::Global,
    },
    StdlibAliasInfo {
        alias: "is_subset",
        canonical: "<=",
        deprecated: true,
        kind: AliasKind::Global,
    },
    StdlibAliasInfo {
        alias: "is_superset",
        canonical: ">=",
        deprecated: true,
        kind: AliasKind::Global,
    },
    // STD-30: global/namespace duplicates. Global top-level names are canonical
    // for the hash and curve families; `std.hash`, `std.crypto` hash members,
    // `std.ec`, and `Curve` spellings are deprecated one-release aliases.
    StdlibAliasInfo {
        alias: "std.crypto.SHA256",
        canonical: "SHA256",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "std.crypto.SHA3_256",
        canonical: "SHA3_256",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "std.crypto.HMAC_SHA256",
        canonical: "HMAC_SHA256",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "std.crypto.BLAKE3",
        canonical: "BLAKE3",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "std.crypto.Poseidon2",
        canonical: "Poseidon2",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "std.hash.SHA256",
        canonical: "SHA256",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "std.hash.SHA3_256",
        canonical: "SHA3_256",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "std.hash.HMAC_SHA256",
        canonical: "HMAC_SHA256",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "std.hash.BLAKE3",
        canonical: "BLAKE3",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "std.hash.Poseidon2",
        canonical: "Poseidon2",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "std.ec.P256",
        canonical: "P256",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "std.ec.P384",
        canonical: "P384",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "std.ec.Ristretto255",
        canonical: "Ristretto255",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "std.ec.BLS12_381",
        canonical: "BLS12_381",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "std.ec.batch_ec_mul",
        canonical: "batch_ec_mul",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "Curve.P256",
        canonical: "P256",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "Curve.P384",
        canonical: "P384",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "Curve.Ristretto255",
        canonical: "Ristretto255",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "Curve.BLS12_381",
        canonical: "BLS12_381",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    // STD-30: canonical lattice static builders live on the global `Lattice`
    // namespace; the `std.lattice.*` copies are deprecated aliases.
    StdlibAliasInfo {
        alias: "std.lattice.Lattice",
        canonical: "Lattice",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "std.lattice.from_generating_set",
        canonical: "Lattice.from_generating_set",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "std.lattice.q_ary_perp",
        canonical: "Lattice.q_ary_perp",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "std.lattice.q_ary_image",
        canonical: "Lattice.q_ary_image",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "std.lattice.ntru",
        canonical: "Lattice.ntru",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "std.lattice.knapsack",
        canonical: "Lattice.knapsack",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "std.lattice.kannan",
        canonical: "Lattice.kannan",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "std.lattice.hnp",
        canonical: "Lattice.hnp",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "Ascon.seal",
        canonical: "Ascon.encrypt",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "Ascon.open",
        canonical: "Ascon.decrypt",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "ZKP.pedersen_commit",
        canonical: "SigmaBullets.pedersen_commit",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "ZKP.prove_ipa",
        canonical: "SigmaBullets.prove_ipa",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "ZKP.verify_ipa",
        canonical: "SigmaBullets.verify_ipa",
        deprecated: true,
        kind: AliasKind::NamespaceMember,
    },
    // Step 8 scheme aliases recorded in the same table (kept as stable facades).
    StdlibAliasInfo {
        alias: "ZKP.prove",
        canonical: "SigmaBullets.prove",
        deprecated: false,
        kind: AliasKind::NamespaceMember,
    },
    StdlibAliasInfo {
        alias: "AdaptorSig.gen_statement",
        canonical: "AdaptorSig.keygen",
        deprecated: false,
        kind: AliasKind::NamespaceMember,
    },
];

/// Look up a deprecated alias by its dotted spelling or suffix.
pub fn lookup_alias(path: &str) -> Option<&'static StdlibAliasInfo> {
    STDLIB_ALIASES.iter().find(|a| a.alias == path)
}

/// Find a deprecated alias matching a dotted callee path (supports `std.*` prefixes).
pub fn lookup_deprecated_alias_path(path: &str) -> Option<&'static StdlibAliasInfo> {
    for alias in STDLIB_ALIASES {
        if !alias.deprecated {
            continue;
        }
        if path == alias.alias {
            return Some(alias);
        }
        // Only namespace-member aliases match as a dotted suffix (prevents global
        // names like `append` / `ROM` from falsely matching `std.list.append` or `foo.ROM`).
        if alias.kind == AliasKind::NamespaceMember
            && path.ends_with(&format!(".{}", alias.alias))
        {
            return Some(alias);
        }
        // Aliases may appear as the root of a longer namespace path, e.g.
        // `PrimeOrderGroup.order()` or `Curve.P256.order()`.
        if path
            .strip_prefix(alias.alias)
            .is_some_and(|rest| rest.starts_with('.'))
        {
            return Some(alias);
        }
    }
    None
}
