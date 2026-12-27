use serde::{Deserialize, Serialize};

/// Security classification for cryptographic, classical, and legacy primitives in ProofOven.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum SecurityStatus {
    Secure,
    StandardizedPqc,
    Legacy,
    Broken,
    Toy,
    Theoretical,
}

/// Structured metadata describing a standard library primitive, its security assumptions,
/// concrete security levels, known attacks, detection signals, and recommended replacements.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PrimitiveMeta {
    pub id: &'static str,
    pub namespace: &'static str,
    pub status: SecurityStatus,
    pub assumptions: &'static str,
    pub classical_bits: &'static str,
    pub quantum_bits: &'static str,
    pub standards: &'static str,
    pub known_attacks: &'static str,
    pub detection: &'static str,
    pub replacement: &'static str,
}

static PRIMITIVE_REGISTRY: &[PrimitiveMeta] = &[
    // ========================================================================
    // Modern Cryptographic Primitives
    // ========================================================================
    PrimitiveMeta {
        id: "AES128",
        namespace: "std.crypto",
        status: SecurityStatus::Secure,
        assumptions: "PRP security of AES-128 permutation (10-round SPN)",
        classical_bits: "128",
        quantum_bits: "64 (Grover)",
        standards: "FIPS 197, NIST SP 800-38D (GCM)",
        known_attacks: "Biclique attack (~2^126.1); cache-timing if table-based; must use authenticated mode (GCM/GCM-SIV)",
        detection: "Verify authenticated encryption mode (avoid raw ECB or unauthenticated CBC)",
        replacement: "AES-256-GCM or ChaCha20-Poly1305 for 128-bit post-quantum symmetric margin",
    },
    PrimitiveMeta {
        id: "ChaCha20",
        namespace: "std.crypto",
        status: SecurityStatus::Secure,
        assumptions: "PRF / stream cipher indistinguishability of 20-round ARX core",
        classical_bits: "256",
        quantum_bits: "128 (Grover)",
        standards: "RFC 8439",
        known_attacks: "Nonce reuse breaks confidentiality (two-time pad); must pair with Poly1305 MAC for integrity",
        detection: "Audit nonce uniqueness and AEAD pairing (ChaCha20-Poly1305)",
        replacement: "XChaCha20-Poly1305 when random nonces are required",
    },
    PrimitiveMeta {
        id: "SHA256",
        namespace: "std.hash",
        status: SecurityStatus::Secure,
        assumptions: "Collision resistance, preimage & second-preimage resistance (Merkle-Damgard)",
        classical_bits: "128 (collision) / 256 (preimage)",
        quantum_bits: "85 (BHT collision) / 128 (Grover preimage)",
        standards: "FIPS 180-4",
        known_attacks: "Length-extension attacks if misused as H(key || msg) instead of HMAC",
        detection: "Flag direct keyed hashing SHA256(key || msg); prefer HMAC_SHA256 or SHA3/BLAKE3",
        replacement: "SHA256 (current standard), HMAC_SHA256 for MACs, or SHA3_256 / BLAKE3",
    },
    PrimitiveMeta {
        id: "SHA3_256",
        namespace: "std.hash",
        status: SecurityStatus::Secure,
        assumptions: "Keccak-f[1600] sponge indifferentiability (capacity c = 512)",
        classical_bits: "128 (collision) / 256 (preimage)",
        quantum_bits: "85 (collision) / 128 (preimage)",
        standards: "FIPS 202",
        known_attacks: "No practical attacks on full 24-round Keccak; immune to length-extension",
        detection: "Recommended modern hash primitive",
        replacement: "SHA3_256 (current standard)",
    },
    PrimitiveMeta {
        id: "BLAKE3",
        namespace: "std.hash",
        status: SecurityStatus::Secure,
        assumptions: "Reduced-round ChaCha-like compression in Merkle tree mode",
        classical_bits: "128 (collision) / 256 (preimage)",
        quantum_bits: "85 (collision) / 128 (preimage)",
        standards: "BLAKE3 Specification (IETF draft / widely deployed)",
        known_attacks: "No practical attacks; immune to length-extension; supports keyed/KDF modes natively",
        detection: "Recommended modern high-throughput hash primitive",
        replacement: "BLAKE3 (current standard)",
    },
    PrimitiveMeta {
        id: "HMAC_SHA256",
        namespace: "std.hash",
        status: SecurityStatus::Secure,
        assumptions: "PRF security of SHA-256 compression function",
        classical_bits: "256 (MAC forgery / PRF)",
        quantum_bits: "128 (Grover)",
        standards: "RFC 2104, FIPS 198-1",
        known_attacks: "Timing leaks if tag comparison is non-constant-time",
        detection: "Verify constant-time tag verification and non-truncated or >=128-bit tags",
        replacement: "HMAC_SHA256 (current standard) or KMAC256",
    },
    PrimitiveMeta {
        id: "P256",
        namespace: "std.ec",
        status: SecurityStatus::Secure,
        assumptions: "ECDLP / CDH / DDH in NIST P-256 (secp256r1) prime-order group",
        classical_bits: "128",
        quantum_bits: "0 (broken by Shor's algorithm)",
        standards: "FIPS 186-5, SEC 2, RFC 8446",
        known_attacks: "Invalid-curve attacks if on-curve checks omitted; Shor's algorithm on CRQC",
        detection: "Verify point-on-curve validation; flag for post-quantum migration roadmap",
        replacement: "MLKEM (FIPS 203) + ML-DSA (FIPS 204) or hybrid P256+MLKEM for quantum resistance",
    },
    PrimitiveMeta {
        id: "Ristretto255",
        namespace: "std.ec",
        status: SecurityStatus::Secure,
        assumptions: "ECDLP / CDH / DDH in prime-order quotient group over Curve25519",
        classical_bits: "126",
        quantum_bits: "0 (broken by Shor's algorithm)",
        standards: "RFC 9496",
        known_attacks: "Eliminates Curve25519 cofactor=8 pitfalls; vulnerable to Shor's algorithm on CRQC",
        detection: "Recommended classical prime-order group; plan hybrid PQC migration for long-term secrets",
        replacement: "MLKEM / ML-DSA for post-quantum security",
    },
    PrimitiveMeta {
        id: "BLS12_381",
        namespace: "std.ec",
        status: SecurityStatus::Secure,
        assumptions: "(Idealized / Symbolic Mock in proofoven-eval) Pairing-friendly ECDLP / BDH / q-SDH on BLS12-381 (G1, G2, GT); runtime models pairings via symbolic exponent tags, not production elliptic-curve pairings",
        classical_bits: "128 (conservative ~120-126 under TNFS; symbolic mock in evaluator)",
        quantum_bits: "0 (broken by Shor's algorithm)",
        standards: "IETF draft-irtf-cfrg-pairing-friendly-curves, EIP-2537 (Idealized / Symbolic Mock in ProofOven runtime)",
        known_attacks: "Subgroup attacks if membership checks skipped; rogue-key attacks without PoP; Shor's algorithm; evaluator mock is NOT for production cryptographic execution",
        detection: "Require subgroup membership checks and Proof-of-Possession for BLS aggregation; note ProofOven runtime uses an Idealized / Symbolic Mock",
        replacement: "Hash/lattice-based signatures & STARKs for post-quantum deployments (or audited blst/arkworks for real BLS12-381)",
    },
    PrimitiveMeta {
        id: "Poseidon2",
        namespace: "std.hash",
        status: SecurityStatus::Secure,
        assumptions: "(Idealized / Symbolic Mock in proofoven-eval) ZK-friendly algebraic sponge hash over F_p; runtime currently uses a domain-separated BLAKE3-mod-p stand-in rather than the concrete Poseidon2 permutation",
        classical_bits: "128 (with standard full round parameters; symbolic mock in evaluator)",
        quantum_bits: "64-128 (Grover / algebraic)",
        standards: "Grassi et al. (2023) Poseidon2 (Idealized / Symbolic Mock in ProofOven runtime)",
        known_attacks: "Reduced-round algebraic/Grobner-basis attacks; evaluator mock is NOT a production Poseidon2 permutation",
        detection: "Verify full recommended round counts; note ProofOven runtime uses an Idealized / Symbolic Mock",
        replacement: "SHA256 / SHA3_256 / BLAKE3 outside ZK circuits, or an audited Poseidon2 implementation for production ZK",
    },
    PrimitiveMeta {
        id: "MLKEM",
        namespace: "std.crypto",
        status: SecurityStatus::StandardizedPqc,
        assumptions: "Module Learning With Errors (MLWE) over R_q = Z_3329[X]/(X^256+1)",
        classical_bits: "128 / 192 / 256 (ML-KEM-512 / 768 / 1024)",
        quantum_bits: "118 / 176 / 233 (Core-SVP quantum estimates)",
        standards: "NIST FIPS 203 (ML-KEM / CRYSTALS-Kyber)",
        known_attacks: "Side-channel leakage during decapsulation if non-constant-time (KyberSlash)",
        detection: "Ensure constant-time FO re-encryption and implicit rejection",
        replacement: "MLKEM (FIPS 203 standardized post-quantum KEM)",
    },
    PrimitiveMeta {
        id: "Shamir",
        namespace: "std.crypto",
        status: SecurityStatus::Secure,
        assumptions: "Information-theoretic (perfect t-out-of-n threshold secrecy over F_p)",
        classical_bits: "Information-theoretic (unconditional)",
        quantum_bits: "Information-theoretic (unconditional)",
        standards: "Shamir (1979), SLIP-0039",
        known_attacks: "No integrity against malicious dealers/shareholders without VSS (Feldman/Pedersen)",
        detection: "Check whether verifiable secret sharing (VSS) is needed for active adversaries",
        replacement: "Feldman/Pedersen VSS or proactive secret sharing when active corruption is possible",
    },
    PrimitiveMeta {
        id: "ElGamal",
        namespace: "std.crypto",
        status: SecurityStatus::Secure,
        assumptions: "DDH (IND-CPA) / CDH in prime-order elliptic curve group",
        classical_bits: "128 (on P256 / Ristretto255)",
        quantum_bits: "0 (broken by Shor's algorithm)",
        standards: "ElGamal (1985), ISO/IEC 18033-2 (DHIES/ECIES)",
        known_attacks: "Malleable (only IND-CPA, not IND-CCA2) unless wrapped with Fujisaki-Okamoto/ZKP; Shor's algorithm",
        detection: "Flag raw ElGamal without CCA protection or NIZK proof of plaintext knowledge",
        replacement: "ECIES / HPKE (RFC 9180) for encryption, or MLKEM for post-quantum KEM",
    },
    PrimitiveMeta {
        id: "SigmaBullets",
        namespace: "std.zk",
        status: SecurityStatus::Secure,
        assumptions: "(Idealized / Symbolic Mock in proofoven-eval) DLOG in prime-order group + Random Oracle Model (Fiat-Shamir); runtime models ZKP.prove/verify with symbolic hash commitments, not production Bulletproofs",
        classical_bits: "128 (symbolic mock in evaluator)",
        quantum_bits: "0 (DLOG broken by Shor's algorithm)",
        standards: "Bulletproofs (Bunz et al. 2018), Sigma Protocols (Schnorr/Cramer) (Idealized / Symbolic Mock in ProofOven runtime)",
        known_attacks: "Frozen Heart (Fiat-Shamir transcript omission) breaks soundness if public inputs omitted; evaluator mock is NOT for production ZKP execution",
        detection: "Verify all public statement elements are hashed into the Fiat-Shamir challenge; note ProofOven runtime uses an Idealized / Symbolic Mock",
        replacement: "Hash-based SNARKs/STARKs or lattice ZKPs for post-quantum soundness (or audited Bulletproofs/Halo2 for production)",
    },
    // ========================================================================
    // Classical Educational Ciphers (`std.classical.*`)
    // ========================================================================
    PrimitiveMeta {
        id: "Caesar",
        namespace: "std.classical",
        status: SecurityStatus::Toy,
        assumptions: "None (26-key monoalphabetic shift cipher)",
        classical_bits: "4.7 (log2 26)",
        quantum_bits: "0",
        standards: "Historical / educational only",
        known_attacks: "Trivial brute force over all 26 shifts; frequency analysis",
        detection: "Any use of std.classical.Caesar in production code is insecure",
        replacement: "AES128 (GCM) or ChaCha20-Poly1305",
    },
    PrimitiveMeta {
        id: "Vigenere",
        namespace: "std.classical",
        status: SecurityStatus::Toy,
        assumptions: "None (periodic polyalphabetic substitution over Z_26)",
        classical_bits: "0 (broken by Kasiski / Friedman / chi-squared)",
        quantum_bits: "0",
        standards: "Historical / educational only",
        known_attacks: "Kasiski examination, Index of Coincidence key-length recovery, per-column frequency analysis",
        detection: "Any use of std.classical.Vigenere in production code is insecure",
        replacement: "AES128 (GCM) or ChaCha20-Poly1305",
    },
    PrimitiveMeta {
        id: "Affine",
        namespace: "std.classical",
        status: SecurityStatus::Toy,
        assumptions: "None (312-key monoalphabetic linear map (a*x + b) mod 26)",
        classical_bits: "8.3 (log2 312)",
        quantum_bits: "0",
        standards: "Historical / educational only",
        known_attacks: "Trivial 312-key brute force; 2 known plaintext characters solve (a, b) algebraically",
        detection: "Any use of std.classical.Affine in production code is insecure",
        replacement: "AES128 (GCM) or ChaCha20-Poly1305",
    },
    PrimitiveMeta {
        id: "Substitution",
        namespace: "std.classical",
        status: SecurityStatus::Toy,
        assumptions: "None (monoalphabetic bijection over 26 letters)",
        classical_bits: "0 (practical ciphertext-only break via n-gram statistics)",
        quantum_bits: "0",
        standards: "Historical / educational only",
        known_attacks: "Unigram/bigram/trigram frequency analysis, hill-climbing / MCMC ciphertext-only attack",
        detection: "Any use of std.classical.Substitution in production code is insecure",
        replacement: "AES128 (GCM) or ChaCha20-Poly1305",
    },
    PrimitiveMeta {
        id: "Hill",
        namespace: "std.classical",
        status: SecurityStatus::Toy,
        assumptions: "None (linear matrix multiplication over Z_26)",
        classical_bits: "0 (broken by known-plaintext linear algebra)",
        quantum_bits: "0",
        standards: "Historical / educational only (Hill 1929)",
        known_attacks: "Trivial known-plaintext attack: 2 linearly independent digrams recover 2x2 key matrix K = C * P^-1 mod 26",
        detection: "Any use of std.classical.Hill in production code is insecure",
        replacement: "AES128 (GCM) or ChaCha20-Poly1305",
    },
    PrimitiveMeta {
        id: "OTP",
        namespace: "std.classical",
        status: SecurityStatus::Theoretical,
        assumptions: "True uniform random key, |key| >= |msg|, single-use only, secure out-of-band key distribution",
        classical_bits: "Information-theoretic (if key is truly random & never reused)",
        quantum_bits: "Information-theoretic (if key is truly random & never reused)",
        standards: "Shannon (1949) theoretical benchmark",
        known_attacks: "Key reuse (crib-dragging / two-time pad) completely breaks confidentiality; provides zero integrity/malleability protection",
        detection: "Flag OTP key reuse or missing MAC (e.g. Wegman-Carter / HMAC_SHA256)",
        replacement: "ChaCha20-Poly1305 or AES-GCM for practical authenticated encryption",
    },
    // ========================================================================
    // Legacy & Broken Primitives (`std.legacy.*`)
    // ========================================================================
    PrimitiveMeta {
        id: "DES",
        namespace: "std.legacy",
        status: SecurityStatus::Broken,
        assumptions: "56-bit key 16-round Feistel block cipher (64-bit block)",
        classical_bits: "56 (practically broken)",
        quantum_bits: "28 (Grover)",
        standards: "FIPS 46-3 (withdrawn 2005)",
        known_attacks: "Exhaustive key search (EFF Deep Crack 1998, COPACOBANA, cloud GPUs in hours); Sweet32 64-bit block collisions; linear/differential cryptanalysis",
        detection: "Lint error on any DES usage outside educational/legacy-interoperability tests",
        replacement: "AES128 / AES-256 (GCM) or ChaCha20-Poly1305",
    },
    PrimitiveMeta {
        id: "TripleDES",
        namespace: "std.legacy",
        status: SecurityStatus::Legacy,
        assumptions: "3-key EDE DES (168-bit key, 112-bit effective security, 64-bit block)",
        classical_bits: "112 (meet-in-the-middle) / 32 (Sweet32 block birthday)",
        quantum_bits: "56 (Grover)",
        standards: "NIST SP 800-67 (disallowed for new applications after 2023)",
        known_attacks: "Sweet32 birthday attack on 64-bit blocks (~32 GB); meet-in-the-middle reduces 3-key 3DES to 112 bits; 2-key 3DES has ~80-bit security",
        detection: "Deprecation warning on TripleDES / 3DES usage; enforce re-keying well below 2^20 blocks if legacy interop required",
        replacement: "AES128 / AES-256 (GCM) or ChaCha20-Poly1305",
    },
    PrimitiveMeta {
        id: "RC4",
        namespace: "std.legacy",
        status: SecurityStatus::Broken,
        assumptions: "256-byte permutation stream cipher (KSA + PRGA)",
        classical_bits: "0 (keystream biases & WEP key recovery)",
        quantum_bits: "0",
        standards: "RFC 6229 (test vectors), RFC 7465 (prohibited in TLS)",
        known_attacks: "Fluhrer-Mantin-Shamir (WEP), Mantin digraph biases, Royal Holloway/NOMORE multi-session plaintext recovery, Bar-Mitzvah attack",
        detection: "Hard error on RC4 usage in any new protocol or TLS cipher suite",
        replacement: "ChaCha20-Poly1305 or AES-GCM",
    },
    PrimitiveMeta {
        id: "MD5",
        namespace: "std.legacy",
        status: SecurityStatus::Broken,
        assumptions: "128-bit Merkle-Damgard hash (collision resistance completely broken)",
        classical_bits: "18 (chosen-prefix/identical-prefix collisions in seconds)",
        quantum_bits: "0",
        standards: "RFC 1321 (deprecated for security by RFC 6151)",
        known_attacks: "Wang et al. (2004) collisions, Stevens et al. chosen-prefix collisions (Flame malware, rogue CA certs), length extension",
        detection: "Hard error on MD5 for signatures, certificates, integrity, or password hashing",
        replacement: "SHA256, SHA3_256, or BLAKE3 (and Argon2id for passwords)",
    },
    PrimitiveMeta {
        id: "SHA1",
        namespace: "std.legacy",
        status: SecurityStatus::Broken,
        assumptions: "160-bit Merkle-Damgard hash (collision resistance broken)",
        classical_bits: "61-63 (SHAttered / chosen-prefix collisions practical)",
        quantum_bits: "0",
        standards: "FIPS 180-4 (disallowed for digital signatures by NIST SP 800-131A)",
        known_attacks: "SHAttered identical-prefix collision (2017, ~2^63), Leurent-Peyrin chosen-prefix collision (2020, ~$45k), length extension",
        detection: "Hard error on SHA1 for signatures, certs, and collision-sensitive commitments",
        replacement: "SHA256, SHA3_256, or BLAKE3",
    },
    PrimitiveMeta {
        id: "CRC32",
        namespace: "std.legacy",
        status: SecurityStatus::Broken,
        assumptions: "Non-cryptographic linear polynomial checksum over GF(2)[X]",
        classical_bits: "0 (linear over GF(2), trivially forgeable)",
        quantum_bits: "0",
        standards: "IEEE 802.3 (error detection ONLY, never cryptographic integrity)",
        known_attacks: "Linearity allows trivial collision/preimage forging and bit-flipping compensation (e.g. WEP ICV forgery)",
        detection: "Flag any use of CRC32 in a cryptographic or adversarial integrity context",
        replacement: "HMAC_SHA256, SHA256, or BLAKE3",
    },
    PrimitiveMeta {
        id: "AES_ECB",
        namespace: "std.legacy",
        status: SecurityStatus::Broken,
        assumptions: "Deterministic block-by-block AES-128 without IV or authentication",
        classical_bits: "0 (fails IND-CPA; leaks plaintext equality)",
        quantum_bits: "0",
        standards: "NIST SP 800-38A (not IND-CPA secure for multi-block messages)",
        known_attacks: "Identical plaintext blocks produce identical ciphertext blocks (ECB penguin); cut-and-paste block replay/reordering",
        detection: "Hard error on AES_ECB for any multi-block or repeated-message encryption",
        replacement: "AES-GCM, AES-GCM-SIV, or ChaCha20-Poly1305",
    },
    PrimitiveMeta {
        id: "AES_CBC_NoMAC",
        namespace: "std.legacy",
        status: SecurityStatus::Broken,
        assumptions: "Unauthenticated AES-128-CBC with PKCS#7 padding",
        classical_bits: "0 (broken under chosen-ciphertext / padding oracle attacks)",
        quantum_bits: "0",
        standards: "NIST SP 800-38A (without MAC fails IND-CCA2)",
        known_attacks: "Vaudenay CBC padding oracle attack (recovers plaintext byte-by-byte), BEAST, POODLE, bit-flipping malleability on next block",
        detection: "Hard error on CBC encryption without Encrypt-then-MAC (HMAC_SHA256) or AEAD",
        replacement: "AES-GCM, ChaCha20-Poly1305, or Encrypt-then-MAC (AES-CBC + HMAC_SHA256)",
    },
    PrimitiveMeta {
        id: "TextbookRSA",
        namespace: "std.legacy",
        status: SecurityStatus::Broken,
        assumptions: "Unpadded modular exponentiation m^e mod n",
        classical_bits: "0 (fails IND-CPA & EUF-CMA regardless of modulus size)",
        quantum_bits: "0 (Shor's algorithm also factors n)",
        standards: "Educational only (never use without OAEP / PSS padding)",
        known_attacks: "Deterministic (fails IND-CPA), multiplicative malleability E(m1)*E(m2)=E(m1*m2), Hastad broadcast attack (small e), Bleichenbacher / Coppersmith small-root attacks, blinding existential forgery",
        detection: "Hard error on raw m^e mod n encryption or signing without OAEP/PSS",
        replacement: "RSA-OAEP / RSA-PSS (classical) or MLKEM + ML-DSA (post-quantum)",
    },
];

/// Returns the complete static registry of ProofOven primitive security metadata.
pub fn all_primitive_meta() -> &'static [PrimitiveMeta] {
    PRIMITIVE_REGISTRY
}

/// Look up primitive security metadata by short id (e.g. `"DES"`, `"AES128"`) or
/// qualified name (e.g. `"std.legacy.DES"`, `"std.classical.Caesar"`).
pub fn lookup_primitive_meta(name: &str) -> Option<&'static PrimitiveMeta> {
    let trimmed = name.trim();
    if trimmed.is_empty() {
        return None;
    }
    // 1. Exact id match
    if let Some(m) = PRIMITIVE_REGISTRY.iter().find(|m| m.id == trimmed) {
        return Some(m);
    }
    // 2. Exact qualified `namespace.id` match
    if let Some(m) = PRIMITIVE_REGISTRY.iter().find(|m| {
        trimmed
            .strip_prefix(m.namespace)
            .and_then(|rest| rest.strip_prefix('.'))
            == Some(m.id)
    }) {
        return Some(m);
    }
    // 3. Case-insensitive match on id or qualified name
    let lower = trimmed.to_ascii_lowercase();
    PRIMITIVE_REGISTRY.iter().find(|m| {
        m.id.eq_ignore_ascii_case(&lower)
            || format!("{}.{}", m.namespace, m.id).eq_ignore_ascii_case(&lower)
    })
}
