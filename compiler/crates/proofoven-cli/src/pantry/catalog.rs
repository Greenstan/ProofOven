use serde::Serialize;

#[derive(Debug, Clone, Serialize)]
pub(super) struct Tier1Engine {
    pub(super) name: &'static str,
    pub(super) version: &'static str,
    pub(super) license: &'static str,
    pub(super) description: &'static str,
}

#[derive(Debug, Clone, Serialize)]
pub(super) struct PackSpec {
    pub(super) name: &'static str,
    pub(super) version: &'static str,
    pub(super) tier: &'static str,
    pub(super) binaries: &'static [&'static str],
    pub(super) license: &'static str,
    pub(super) description: &'static str,
    pub(super) install_hint: &'static str,
}

#[derive(Debug, Clone, Serialize)]
pub(super) struct CatalogEntry {
    pub(super) name: &'static str,
    pub(super) kind: &'static str,
    pub(super) version: &'static str,
    pub(super) license: &'static str,
    pub(super) description: &'static str,
    pub(super) tags: &'static [&'static str],
}

pub(super) const TIER1_ENGINES: &[Tier1Engine] = &[
    Tier1Engine {
        name: "egg",
        version: "0.9",
        license: "MIT",
        description: "E-graph algebraic equality saturation & symbolic rewriter",
    },
    Tier1Engine {
        name: "p256-ec",
        version: "0.1",
        license: "MIT OR Apache-2.0",
        description: "Zero-alloc elliptic curve arithmetic & scalar field ops (P-256 / Ed25519)",
    },
    Tier1Engine {
        name: "blake3",
        version: "1.5",
        license: "CC0-1.0 OR Apache-2.0",
        description: "Deterministic BLAKE3 hashing for IR, lockfiles, and provenance",
    },
    Tier1Engine {
        name: "sha2",
        version: "0.10",
        license: "MIT OR Apache-2.0",
        description: "SHA-256 / SHA-512 cryptographic hash primitives",
    },
    Tier1Engine {
        name: "aes",
        version: "0.8",
        license: "MIT OR Apache-2.0",
        description: "AES-128 / AES-256 block cipher primitives",
    },
    Tier1Engine {
        name: "rand_chacha",
        version: "0.3",
        license: "MIT OR Apache-2.0",
        description: "Deterministic ChaCha20 CSPRNG for seeded execution & sweeps",
    },
    Tier1Engine {
        name: "rayon",
        version: "1.10",
        license: "MIT OR Apache-2.0",
        description: "Parallel work-stealing Monte Carlo sweep & cryptanalysis runtime",
    },
];

pub(super) const SUPPORTED_PACKS: &[PackSpec] = &[
    PackSpec {
        name: "@pack/smt",
        version: "0.1.0",
        tier: "tier2",
        binaries: &["z3", "cvc5", "bitwuzla"],
        license: "MIT OR Apache-2.0",
        description: "SMT solvers (Z3 / cvc5 / Bitwuzla) for bit-vector & bounded verification",
        install_hint: "Install z3, cvc5, or bitwuzla on PATH (e.g. apt/brew install z3)",
    },
    PackSpec {
        name: "@pack/verify-rust",
        version: "0.1.0",
        tier: "tier2",
        binaries: &["aeneas", "charon", "verus", "kani"],
        license: "Apache-2.0",
        description: "Formal verification bridge (Aeneas / Verus / Kani) for Stage B Rust codegen",
        install_hint: "Install aeneas/charon or kani on PATH for Rust implementation verification",
    },
    PackSpec {
        name: "@pack/groebner",
        version: "0.1.0",
        tier: "tier2",
        binaries: &["msolve", "sage"],
        license: "GPL-2.0-or-later (external CLI)",
        description: "Gröbner basis & multivariate algebraic cryptanalysis (msolve / SageMath)",
        install_hint: "Install msolve or sage on PATH for algebraic attack acceleration",
    },
    PackSpec {
        name: "@pack/sieving",
        version: "0.1.0",
        tier: "tier2",
        binaries: &["cado-nfs", "flint", "fplll"],
        license: "LGPL-2.1-or-later (external CLI)",
        description: "Lattice reduction (fplll) & number-field sieving (CADO-NFS / FLINT)",
        install_hint: "Install fplll, flint, or cado-nfs on PATH for lattice/factoring solvers",
    },
    PackSpec {
        name: "@pack/lean",
        version: "0.1.0",
        tier: "tier2",
        binaries: &["lean", "lake", "elan"],
        license: "Apache-2.0",
        description: "Lean 4 kernel & Lake toolchain for live L3 ProofCertificateV1 checking",
        install_hint: "Install elan/lean4 (https://lean-lang.org/install/) for L3 certification",
    },
];

pub(super) const CATALOG: &[CatalogEntry] = &[
    // .oven packages
    CatalogEntry {
        name: "oven-std",
        kind: "package",
        version: "0.1.0",
        license: "MIT",
        description: "ProofOven core cryptographic types, algebraic groups, and utilities",
        tags: &["core", "stdlib", "groups", "bytes"],
    },
    CatalogEntry {
        name: "oven-aead",
        kind: "package",
        version: "0.1.2",
        license: "MIT",
        description: "Authenticated encryption specs (AES-GCM, ChaCha20-Poly1305, SIV) & IND-CCA games",
        tags: &["aead", "symmetric", "aes", "chacha", "ind-cca"],
    },
    CatalogEntry {
        name: "oven-sigs",
        kind: "package",
        version: "0.1.1",
        license: "MIT",
        description: "Digital signatures (Schnorr, Ed25519, ECDSA, BLS) with EUF-CMA proof templates",
        tags: &["signatures", "schnorr", "ed25519", "ecdsa", "euf-cma"],
    },
    CatalogEntry {
        name: "oven-zk",
        kind: "package",
        version: "0.1.0",
        license: "MIT",
        description: "Zero-knowledge sigma protocols, Fiat-Shamir transforms, and zk_tx gadgets",
        tags: &["zk", "zkp", "sigma", "fiat-shamir", "schnorr"],
    },
    CatalogEntry {
        name: "oven-mpc",
        kind: "package",
        version: "0.1.0",
        license: "MIT",
        description: "Multi-party computation (OT, Beaver triples, Yao garbled circuits, UC functionalities)",
        tags: &["mpc", "ot", "uc", "garbled", "secret-sharing"],
    },
    CatalogEntry {
        name: "oven-pq-kem",
        kind: "package",
        version: "0.1.0",
        license: "MIT",
        description: "Post-quantum KEMs (ML-KEM / Kyber, Fujisaki-Okamoto transform, QROM bounds)",
        tags: &["pq", "post-quantum", "kem", "kyber", "lwe", "mlwe", "qrom"],
    },
    CatalogEntry {
        name: "oven-tls13",
        kind: "package",
        version: "0.1.0",
        license: "MIT",
        description: "TLS 1.3 handshake key schedule, HKDF transcript binding, and downgrade checks",
        tags: &["tls", "handshake", "ake", "hkdf", "protocol"],
    },
    CatalogEntry {
        name: "oven-noise",
        kind: "package",
        version: "0.1.0",
        license: "MIT",
        description: "Noise Protocol Framework patterns (XX, IK, NK) with formal forward-secrecy games",
        tags: &["noise", "ake", "dh", "forward-secrecy"],
    },
    // stdlib modules
    CatalogEntry {
        name: "std.hash.SHA256",
        kind: "stdlib",
        version: "0.1.0",
        license: "MIT",
        description: "SHA-256 cryptographic hash function & collision-resistance model",
        tags: &["hash", "sha256", "rom", "stdlib"],
    },
    CatalogEntry {
        name: "std.hash.BLAKE3",
        kind: "stdlib",
        version: "0.1.0",
        license: "MIT",
        description: "BLAKE3 keyed/unkeyed hash and KDF primitive",
        tags: &["hash", "blake3", "kdf", "stdlib"],
    },
    CatalogEntry {
        name: "std.cipher.AES128",
        kind: "stdlib",
        version: "0.1.0",
        license: "MIT",
        description: "AES-128 block cipher (PRP model and concrete byte implementation)",
        tags: &["cipher", "aes", "prp", "block-cipher", "stdlib"],
    },
    CatalogEntry {
        name: "std.ec.P256",
        kind: "stdlib",
        version: "0.1.0",
        license: "MIT",
        description: "NIST P-256 prime-order elliptic curve group",
        tags: &["ec", "p256", "curve", "group", "stdlib"],
    },
    CatalogEntry {
        name: "std.ec.Ed25519",
        kind: "stdlib",
        version: "0.1.0",
        license: "MIT",
        description: "Curve25519 / Ed25519 twisted Edwards group & cofactor handling",
        tags: &["ec", "ed25519", "curve25519", "group", "stdlib"],
    },
    CatalogEntry {
        name: "std.field.GF256",
        kind: "stdlib",
        version: "0.1.0",
        license: "MIT",
        description: "Finite field GF(2^8) with AES irreducible polynomial",
        tags: &["field", "gf256", "finite-field", "aes", "stdlib"],
    },
    // assumptions
    CatalogEntry {
        name: "assumption.DDH",
        kind: "assumption",
        version: "0.1.0",
        license: "MIT",
        description: "Decisional Diffie-Hellman hardness assumption over prime-order groups",
        tags: &["ddh", "dh", "group", "assumption"],
    },
    CatalogEntry {
        name: "assumption.CDH",
        kind: "assumption",
        version: "0.1.0",
        license: "MIT",
        description: "Computational Diffie-Hellman hardness assumption",
        tags: &["cdh", "dh", "group", "assumption"],
    },
    CatalogEntry {
        name: "assumption.LWE",
        kind: "assumption",
        version: "0.1.0",
        license: "MIT",
        description: "Learning With Errors post-quantum lattice assumption",
        tags: &["lwe", "lattice", "post-quantum", "assumption"],
    },
    CatalogEntry {
        name: "assumption.ROM",
        kind: "assumption",
        version: "0.1.0",
        license: "MIT",
        description: "Programmable Random Oracle Model idealization",
        tags: &["rom", "oracle", "hash", "assumption"],
    },
    CatalogEntry {
        name: "assumption.PRF",
        kind: "assumption",
        version: "0.1.0",
        license: "MIT",
        description: "Pseudorandom Function indistinguishability assumption",
        tags: &["prf", "symmetric", "assumption"],
    },
    // detectors
    CatalogEntry {
        name: "detector.nonce-reuse",
        kind: "detector",
        version: "0.1.0",
        license: "MIT",
        description: "Detects ECDSA/Schnorr/CTR/GCM nonce reuse and linear key recovery",
        tags: &["detector", "nonce", "ecdsa", "gcm", "falsifier"],
    },
    CatalogEntry {
        name: "detector.weak-prng",
        kind: "detector",
        version: "0.1.0",
        license: "MIT",
        description: "Detects low-entropy or predictable LCG/constant randomness in keygen",
        tags: &["detector", "prng", "entropy", "falsifier"],
    },
    CatalogEntry {
        name: "detector.small-subgroup",
        kind: "detector",
        version: "0.1.0",
        license: "MIT",
        description: "Detects missing cofactor / subgroup membership checks in DH & EC protocols",
        tags: &["detector", "subgroup", "cofactor", "ec", "falsifier"],
    },
    CatalogEntry {
        name: "detector.domain-sep",
        kind: "detector",
        version: "0.1.0",
        license: "MIT",
        description: "Detects missing domain separation across multi-context hash/RO calls",
        tags: &["detector", "domain-sep", "hash", "oracle", "lint"],
    },
    CatalogEntry {
        name: "detector.caesar-freq",
        kind: "detector",
        version: "0.1.0",
        license: "MIT",
        description: "Frequency-analysis and keyspace exhaustion detector for classical ciphers",
        tags: &["detector", "classical", "caesar", "frequency", "falsifier"],
    },
    // @pack/* packs
    CatalogEntry {
        name: "@pack/smt",
        kind: "pack",
        version: "0.1.0",
        license: "MIT OR Apache-2.0",
        description: "Tier 2 SMT solver pack (z3, cvc5, bitwuzla)",
        tags: &["pack", "tier2", "smt", "z3", "cvc5", "bitwuzla"],
    },
    CatalogEntry {
        name: "@pack/verify-rust",
        kind: "pack",
        version: "0.1.0",
        license: "Apache-2.0",
        description: "Tier 2 Rust verification pack (aeneas, charon, verus, kani)",
        tags: &["pack", "tier2", "rust", "aeneas", "verus", "kani", "verify"],
    },
    CatalogEntry {
        name: "@pack/groebner",
        kind: "pack",
        version: "0.1.0",
        license: "GPL-2.0-or-later (external CLI)",
        description: "Tier 2 Gröbner basis algebraic solver pack (msolve, sage)",
        tags: &["pack", "tier2", "groebner", "msolve", "sage", "algebraic"],
    },
    CatalogEntry {
        name: "@pack/sieving",
        kind: "pack",
        version: "0.1.0",
        license: "LGPL-2.1-or-later (external CLI)",
        description: "Tier 2 lattice reduction & sieving pack (cado-nfs, flint, fplll)",
        tags: &["pack", "tier2", "sieving", "lattice", "fplll", "flint"],
    },
    CatalogEntry {
        name: "@pack/lean",
        kind: "pack",
        version: "0.1.0",
        license: "Apache-2.0",
        description: "Tier 2 Lean 4 kernel & Lake certification pack (lean, lake, elan)",
        tags: &["pack", "tier2", "lean", "lean4", "lake", "kernel", "l3"],
    },
];

pub(super) const ALLOWED_LICENSES: &[&str] = &[
    "MIT OR Apache-2.0",
    "Apache-2.0 OR MIT",
    "MIT",
    "Apache-2.0",
    "BSD-3-Clause",
    "BSD-2-Clause",
    "ISC",
    "CC0-1.0 OR Apache-2.0",
];

pub(super) fn find_pack_spec(name: &str) -> Option<&'static PackSpec> {
    SUPPORTED_PACKS.iter().find(|p| p.name == name)
}

pub(super) fn find_catalog_package(name: &str) -> Option<&'static CatalogEntry> {
    CATALOG
        .iter()
        .find(|e| e.kind == "package" && e.name == name)
}

pub(super) fn supported_pack_names() -> String {
    SUPPORTED_PACKS
        .iter()
        .map(|p| p.name)
        .collect::<Vec<_>>()
        .join(", ")
}
