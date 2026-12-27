use proofoven_syntax::*;
use std::collections::BTreeSet;

/// Security classification for stdlib cryptographic primitives.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PrimitiveStatus {
    Recommended,
    Legacy,
    Broken,
}

/// Static security metadata for a stdlib cryptographic primitive.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PrimitiveInfo {
    pub name: &'static str,
    pub category: &'static str,
    pub status: PrimitiveStatus,
    pub classical_bits: &'static str,
    pub quantum_bits: &'static str,
    pub known_attacks: &'static str,
    pub replacement: &'static str,
    pub broken_assumption: &'static str,
}

/// A detected import or usage of a broken or legacy primitive in an AST.
#[derive(Debug, Clone)]
pub struct LegacyPrimitiveFinding {
    pub primitive: &'static PrimitiveInfo,
    pub span: Span,
    pub context: String,
    pub in_protocol: Option<String>,
    pub is_import: bool,
    pub allowed_by_attr: bool,
}

static STDLIB_PRIMITIVES: &[PrimitiveInfo] = &[
    // --- Recommended modern primitives ---
    PrimitiveInfo {
        name: "AES128",
        category: "Symmetric Block Cipher",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128 bits",
        quantum_bits: "64 bits (Grover)",
        known_attacks: "Biclique (~126.1 bits, theoretical); use inside an AEAD mode such as AES_GCM",
        replacement: "None (NIST FIPS 197; pair with GCM/CTR-HMAC for encryption, or AES256 for 128-bit PQ)",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "AES256",
        category: "Symmetric Block Cipher",
        status: PrimitiveStatus::Recommended,
        classical_bits: "256 bits",
        quantum_bits: "128 bits (Grover)",
        known_attacks: "Related-key attacks (theoretical); no practical single-key attacks",
        replacement: "None (NIST FIPS 197; pair with AES_GCM for authenticated encryption)",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "AES_GCM",
        category: "Authenticated Encryption (AEAD)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128–256 bits (96-bit nonce)",
        quantum_bits: "64–128 bits (Grover)",
        known_attacks: "Catastrophic GHASH forgery & keystream reuse if a nonce is ever reused",
        replacement: "None (NIST SP 800-38D; use AES_GCM_SIV or XChaCha20Poly1305 for nonce-misuse resistance)",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "ChaCha20",
        category: "Stream Cipher",
        status: PrimitiveStatus::Recommended,
        classical_bits: "256 bits",
        quantum_bits: "128 bits (Grover)",
        known_attacks: "No practical attacks on full 20 rounds; pair with Poly1305 for authentication",
        replacement: "None (IETF RFC 8439; prefer ChaCha20Poly1305 for AEAD)",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "ChaCha20Poly1305",
        category: "Authenticated Encryption (AEAD)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "256 bits",
        quantum_bits: "128 bits (Grover)",
        known_attacks: "Nonce reuse breaks confidentiality and Poly1305 one-time key; constant-time in software",
        replacement: "None (IETF RFC 8439 standard AEAD)",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "ChaCha20_Poly1305",
        category: "Authenticated Encryption (AEAD)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "256 bits",
        quantum_bits: "128 bits (Grover)",
        known_attacks: "Nonce reuse breaks confidentiality and Poly1305 one-time key; constant-time in software",
        replacement: "None (IETF RFC 8439 standard AEAD)",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "AES_CMAC",
        category: "Message Authentication Code (Block-Cipher CMAC)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128 bits (key) / 64 bits (block birthday)",
        quantum_bits: "64 bits (Grover)",
        known_attacks: "Birthday forgery after ~2^64 blocks; safe for variable-length messages unlike raw CBC-MAC",
        replacement: "None (NIST SP 800-38B / RFC 4493 standard MAC; pair with AES_GCM or HMAC_SHA256 for 128-bit tag margin)",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "AES_CTR",
        category: "Unauthenticated Symmetric Confidentiality Mode (CTR)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128–256 bits confidentiality only (0 bits integrity without MAC)",
        quantum_bits: "64–128 bits confidentiality (Grover)",
        known_attacks: "Malleable bit-flipping without MAC/AEAD; catastrophic keystream reuse if IV/counter is ever repeated",
        replacement: "Use AES_GCM or ChaCha20_Poly1305, or pair AES_CTR with HMAC_SHA256 / AES_CMAC (Encrypt-then-MAC)",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "AES_CFB",
        category: "Unauthenticated Symmetric Confidentiality Mode (CFB)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128–256 bits confidentiality only (0 bits integrity without MAC)",
        quantum_bits: "64–128 bits confidentiality (Grover)",
        known_attacks: "Malleable without MAC/AEAD; IV reuse leaks XOR of first plaintext blocks",
        replacement: "Use AES_GCM or ChaCha20_Poly1305, or pair AES_CFB with HMAC_SHA256 / AES_CMAC (Encrypt-then-MAC)",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "AES_OFB",
        category: "Unauthenticated Symmetric Confidentiality Mode (OFB)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128–256 bits confidentiality only (0 bits integrity without MAC)",
        quantum_bits: "64–128 bits confidentiality (Grover)",
        known_attacks: "Malleable bit-flipping without MAC/AEAD; IV reuse causes full keystream reuse",
        replacement: "Use AES_GCM or ChaCha20_Poly1305, or pair AES_OFB with HMAC_SHA256 / AES_CMAC (Encrypt-then-MAC)",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "SHA256",
        category: "Cryptographic Hash",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128 bits (collision) / 256 bits (preimage)",
        quantum_bits: "85–128 bits (collision) / 128 bits (Grover preimage)",
        known_attacks: "Length-extension on raw Merkle-Damgard construction (use HMAC_SHA256 for MACs)",
        replacement: "None (NIST FIPS 180-4; BLAKE3 or SHA3_256 for length-extension immunity)",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "SHA512",
        category: "Cryptographic Hash",
        status: PrimitiveStatus::Recommended,
        classical_bits: "256 bits (collision) / 512 bits (preimage)",
        quantum_bits: "170–256 bits (collision) / 256 bits (Grover preimage)",
        known_attacks: "Length-extension on raw Merkle-Damgard construction; no practical collision attacks",
        replacement: "None (NIST FIPS 180-4)",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "SHA3_256",
        category: "Cryptographic Hash (Keccak Sponge)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128 bits (collision) / 256 bits (preimage)",
        quantum_bits: "85–128 bits (collision) / 128 bits (Grover preimage)",
        known_attacks: "Immune to length-extension attacks; no practical attacks on full 24-round Keccak-f[1600]",
        replacement: "None (NIST FIPS 202 standard)",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "SHA3_512",
        category: "Cryptographic Hash (Keccak Sponge)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "256 bits (collision) / 512 bits (preimage)",
        quantum_bits: "170–256 bits (collision) / 256 bits (Grover preimage)",
        known_attacks: "Immune to length-extension attacks; no practical attacks",
        replacement: "None (NIST FIPS 202 standard)",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "BLAKE3",
        category: "Cryptographic Hash / XOF / PRF",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128 bits (collision) / 256 bits (preimage & PRF)",
        quantum_bits: "85–128 bits (collision) / 128 bits (Grover preimage)",
        known_attacks: "No practical attacks; immune to length-extension, supports keyed MAC & KDF modes",
        replacement: "None (modern high-speed Merkle-tree hash)",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "MLKEM",
        category: "Post-Quantum KEM (Module-LWE)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "118–256 bits (ML-KEM-512/768/1024 Core-SVP)",
        quantum_bits: "107–232 bits (post-quantum secure)",
        known_attacks: "No practical attacks; lattice Core-SVP / BKZ sieving determines concrete parameters",
        replacement: "None (NIST FIPS 203 post-quantum KEM standard)",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "MLDSA",
        category: "Post-Quantum Digital Signature (Module-LWE/SIS)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128–256 bits (ML-DSA-44/65/87)",
        quantum_bits: "115–230 bits (post-quantum secure)",
        known_attacks: "No practical attacks; protect signing randomness / hedged deterministic mode",
        replacement: "None (NIST FIPS 204 post-quantum signature standard)",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "P256",
        category: "Elliptic Curve Group (NIST secp256r1)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128 bits (Pollard-rho ECDLP)",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "Shor's quantum algorithm; non-constant-time scalar multiplication side channels",
        replacement: "None for classical 128-bit (use P384 for non-tight reductions, MLKEM/MLDSA for PQ)",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "P384",
        category: "Elliptic Curve Group (NIST secp384r1)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "192 bits (Pollard-rho ECDLP)",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "Shor's quantum algorithm; safe margin for non-tight multi-round hybrid reductions",
        replacement: "None for classical 192-bit (use MLKEM/MLDSA for post-quantum)",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "Ristretto255",
        category: "Prime-Order Elliptic Curve Group (RFC 9496)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "126.4 bits (Pollard-rho ECDLP)",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "Shor's quantum algorithm; eliminates Curve25519 cofactor-8 small-subgroup attacks",
        replacement: "None for prime-order classical protocols (use P384 if non-tight loss drops below 128b, MLKEM/MLDSA for PQ)",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "Ed25519",
        category: "Digital Signature (EdDSA)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "126.4 bits",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "Shor's quantum algorithm; cofactor malleability unless strict RFC 8032 / ZIP-215 verification is enforced",
        replacement: "None for classical signatures (use MLDSA for post-quantum)",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "X25519",
        category: "Key Exchange (ECDH)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "126.4 bits",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "Shor's quantum algorithm; always hash shared secret through HKDF/SHA256",
        replacement: "None for classical ECDH (combine with MLKEM for hybrid post-quantum KEM)",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "BLS12_381",
        category: "Pairing-Friendly Elliptic Curve (Idealized / Symbolic Mock)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "~126–128 bits (TNFS / Pollard-rho; symbolic mock in proofoven-eval)",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "Shor's quantum algorithm; rogue-key attacks on BLS aggregation without PoP; note ProofOven runtime models BLS12_381 as an Idealized / Symbolic Mock (exponent-tag stand-in, not production pairings)",
        replacement: "None for pairing-based specs (use audited blst/arkworks for production pairings; MLDSA / lattice proofs for post-quantum)",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "Poseidon2",
        category: "ZK-Friendly Algebraic Sponge Hash (Goldilocks F_p)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128 bits (concrete Goldilocks algebraic Poseidon2 permutation, p = 2^64 - 2^32 + 1)",
        quantum_bits: "64–128 bits (Grover / algebraic)",
        known_attacks: "Reduced-round algebraic/Gröbner-basis attacks; requires full external and internal round counts",
        replacement: "None for arithmetic ZK circuits (use SHA256/SHA3_256/BLAKE3 outside ZK)",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "HMAC_SHA256",
        category: "Message Authentication Code (MAC)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "256 bits (key) / 128 bits (PRF/MAC)",
        quantum_bits: "128 bits (Grover)",
        known_attacks: "Timing leaks if tag comparison is not constant-time; immune to length-extension",
        replacement: "None (RFC 2104 / FIPS 198-1 standard)",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "HKDF",
        category: "Key Derivation Function (KDF)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128–256 bits (per underlying hash)",
        quantum_bits: "64–128 bits",
        known_attacks: "Weak if used on low-entropy passwords (use Argon2id for passwords)",
        replacement: "None (RFC 5869 standard KDF)",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "Argon2id",
        category: "Memory-Hard Password Hashing / KDF",
        status: PrimitiveStatus::Recommended,
        classical_bits: "Configurable (memory-hard against GPU/ASIC)",
        quantum_bits: "Grover speedup mitigated by memory hardness",
        known_attacks: "Weak if configured with insufficient memory/iterations",
        replacement: "None (RFC 9106 / Password Hashing Competition winner)",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "ElGamal",
        category: "Public-Key / Homomorphic Encryption",
        status: PrimitiveStatus::Recommended,
        classical_bits: "Per group G (128b on P256, 192b on P384)",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "Malleable (IND-CPA only, not IND-CCA without ZKP/FO transform); broken by Shor",
        replacement: "Pair with SigmaBullets / FO transform for malicious/CCA security; MLKEM for PQ",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "Schnorr",
        category: "Sigma Protocol / Digital Signature",
        status: PrimitiveStatus::Recommended,
        classical_bits: "Per group G (note non-tight forking-lemma loss)",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "Frozen Heart (weak Fiat-Shamir), nonce reuse key recovery, concurrent ROS attack",
        replacement: "Bind full transcript in Fiat-Shamir; use fresh nonces; MLDSA for PQ",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "Shamir",
        category: "Information-Theoretic Secret Sharing",
        status: PrimitiveStatus::Recommended,
        classical_bits: "Information-theoretic (infinity for < t shares)",
        quantum_bits: "Information-theoretic (post-quantum secure)",
        known_attacks: "No verifiability without Feldman/Pedersen commitments (active adversary)",
        replacement: "None (add Feldman/Pedersen VSS for malicious dealers)",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "SigmaBullets",
        category: "Zero-Knowledge Proof System — Sigma + Bulletproofs (Idealized / Symbolic Mock)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "Per group G (128b+; symbolic mock in proofoven-eval)",
        quantum_bits: "0 bits (discrete-log based)",
        known_attacks: "Requires strong Fiat-Shamir transcript binding and ZKP.KnowledgeSoundness for extraction; note ProofOven runtime models SigmaBullets as an Idealized / Symbolic Mock (not production Bulletproofs)",
        replacement: "None for classical transparent ZK specs (use audited Bulletproofs/Halo2 in production, or STARK/lattice ZK for PQ)",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "RSA_OAEP",
        category: "Public-Key Encryption (IND-CCA2)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "112b (2048-bit) / 128b (3072-bit) via GNFS",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "GNFS factoring on small moduli (< 2048 bits), Shor's quantum algorithm, Manger oracle if unmasked",
        replacement: "Use >= 3072-bit modulus for 128-bit classical security, or MLKEM for PQ",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "RSA_PSS",
        category: "Digital Signature (EUF-CMA)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "112b (2048-bit) / 128b (3072-bit) via GNFS",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "GNFS factoring on small moduli (< 2048 bits), Shor's quantum algorithm",
        replacement: "Use >= 3072-bit modulus for 128-bit classical security, or MLDSA/Ed25519",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "Rabin",
        category: "Public-Key Trapdoor Permutation / Encryption (Squaring mod N)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "112b (2048-bit) / 128b (3072-bit) via GNFS factoring",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "Chosen-ciphertext attack (CCA) factors N via decryption oracle unless redundancy/OAEP padding is enforced; broken by Shor's quantum algorithm",
        replacement: "Enforce CCA redundancy/OAEP padding or use RSA_OAEP; use MLKEM for post-quantum",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "GoldwasserMicali",
        category: "Probabilistic Public-Key Encryption (Quadratic Residuosity, XOR-Homomorphic)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "112b (2048-bit) / 128b (3072-bit) via GNFS factoring",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "IND-CPA only (XOR-homomorphic, malleable under CCA); high ciphertext expansion (1 modulus per bit); broken by Shor's quantum algorithm",
        replacement: "Use hybrid AES_GCM + RSA_OAEP/MLKEM for general-purpose PKE",
        broken_assumption: "",
    },
    PrimitiveInfo {
        name: "Paillier",
        category: "Additively Homomorphic Public-Key Encryption (DCR)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "112b (2048-bit) / 128b (3072-bit) via GNFS factoring",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "IND-CPA only (additively malleable, not IND-CCA without ZKP); broken by Shor's quantum algorithm",
        replacement: "Pair with ZKP range/well-formedness proofs for malicious security; use lattice/RLWE FHE for post-quantum",
        broken_assumption: "",
    },
    // --- Legacy / Weak primitives (W_LEGACY_PRIMITIVE, BURNT WEAK) ---
    PrimitiveInfo {
        name: "CBC_MAC",
        category: "Legacy Message Authentication Code (Fixed-Length Only)",
        status: PrimitiveStatus::Legacy,
        classical_bits: "0 bits on variable-length messages / 64 bits (block birthday) on fixed-length",
        quantum_bits: "64 bits (Grover, fixed-length only)",
        known_attacks: "Trivial length-extension / concatenation forgery on variable-length messages (m || (m' xor t))",
        replacement: "AES_CMAC or HMAC_SHA256",
        broken_assumption: "Raw CBC-MAC is forgeable on variable-length messages unless strictly domain-restricted to fixed-length inputs",
    },
    PrimitiveInfo {
        name: "TripleDES",
        category: "Legacy Block Cipher (64-bit block)",
        status: PrimitiveStatus::Legacy,
        classical_bits: "32 bits (Sweet32 64-bit block birthday) / 112 bits (key)",
        quantum_bits: "~56 bits (Grover)",
        known_attacks: "Sweet32 birthday collision after 2^32 blocks (~32 GB), meet-in-the-middle; NIST SP 800-131A disallowed",
        replacement: "AES_GCM (AES128/AES256) or ChaCha20Poly1305",
        broken_assumption: "64-bit block size vulnerable to Sweet32 birthday collisions (~2^32 blocks) and deprecated 112-bit effective key strength",
    },
    PrimitiveInfo {
        name: "AES_CBC_NoMAC",
        category: "Legacy Unauthenticated Encryption Mode",
        status: PrimitiveStatus::Legacy,
        classical_bits: "0 bits integrity (IND-CCA broken) / 128–256 bits confidentiality only",
        quantum_bits: "0 bits integrity",
        known_attacks: "Vaudenay CBC padding-oracle plaintext recovery, bit-flipping malleability (fails IND-CCA / INT-CTXT)",
        replacement: "AES_GCM or ChaCha20Poly1305 (or Encrypt-then-MAC with HMAC_SHA256)",
        broken_assumption: "Unauthenticated CBC mode fails IND-CCA / INT-CTXT and is vulnerable to padding-oracle and ciphertext malleability attacks",
    },
    // --- Broken / Toy primitives (W_BROKEN_PRIMITIVE, BURNT) ---
    PrimitiveInfo {
        name: "MD5",
        category: "Broken Hash Function",
        status: PrimitiveStatus::Broken,
        classical_bits: "~18 bits (collision) — BROKEN",
        quantum_bits: "~18 bits — BROKEN",
        known_attacks: "Practical collisions in milliseconds (Wang et al. 2004), chosen-prefix collisions (Stevens et al., Flame CA forgery)",
        replacement: "SHA256 or BLAKE3 (std.hash.SHA256 / std.hash.BLAKE3)",
        broken_assumption: "MD5 collision resistance is completely broken (~2^18 operations; practical chosen-prefix collisions)",
    },
    PrimitiveInfo {
        name: "SHA1",
        category: "Broken Hash Function",
        status: PrimitiveStatus::Broken,
        classical_bits: "~63 bits (collision) — BROKEN",
        quantum_bits: "~63 bits — BROKEN",
        known_attacks: "SHAttered practical collision (Stevens et al. 2017), chosen-prefix collision (~2^63.4, Leurent-Peyrin 2020)",
        replacement: "SHA256, SHA3_256, or BLAKE3",
        broken_assumption: "SHA-1 collision resistance is broken (SHAttered / chosen-prefix collisions at ~2^63 work)",
    },
    PrimitiveInfo {
        name: "DES",
        category: "Broken Block Cipher (56-bit key)",
        status: PrimitiveStatus::Broken,
        classical_bits: "56 bits (key) / 32 bits (block birthday) — BROKEN",
        quantum_bits: "28 bits (Grover) — BROKEN",
        known_attacks: "Trivial 56-bit exhaustive key search (EFF Deep Crack 1998, FPGA clusters < 1 day), linear/differential cryptanalysis",
        replacement: "AES_GCM or ChaCha20",
        broken_assumption: "DES 56-bit key space is trivially broken by brute-force exhaustive search and 64-bit block collisions",
    },
    PrimitiveInfo {
        name: "DoubleDES",
        category: "Broken Block Cipher (2-Key DES, Meet-in-the-Middle)",
        status: PrimitiveStatus::Broken,
        classical_bits: "~57 bits (Meet-in-the-Middle) / 32 bits (64-bit block birthday) — BROKEN",
        quantum_bits: "~28–56 bits — BROKEN",
        known_attacks: "Meet-in-the-Middle attack (Diffie–Hellman 1977) reduces 112-bit key to ~2^57 time and 2^56 space; Sweet32 64-bit block collisions",
        replacement: "AES_GCM or ChaCha20_Poly1305",
        broken_assumption: "Double-DES provides only ~57 bits of effective security due to Meet-in-the-Middle attacks",
    },
    PrimitiveInfo {
        name: "RC4",
        category: "Broken Stream Cipher",
        status: PrimitiveStatus::Broken,
        classical_bits: "Broken (keystream biases, RFC 7465 prohibited)",
        quantum_bits: "Broken classically",
        known_attacks: "Fluhrer-Mantin-Shamir (WEP), Royal Holloway multi-session biases, Bar-Mitzvah & NOMORE attacks",
        replacement: "ChaCha20 or AES_GCM",
        broken_assumption: "RC4 keystream is severely biased and distinguishable from uniform (prohibited by RFC 7465)",
    },
    PrimitiveInfo {
        name: "AES_ECB",
        category: "Broken Encryption Mode (Deterministic ECB)",
        status: PrimitiveStatus::Broken,
        classical_bits: "0 bits (IND-CPA broken)",
        quantum_bits: "0 bits (IND-CPA broken)",
        known_attacks: "Deterministic identical-block leakage (ECB penguin), cut-and-paste block rearrangement (BRK-ECB)",
        replacement: "AES_GCM or ChaCha20Poly1305",
        broken_assumption: "ECB mode is deterministic and fails IND-CPA by leaking equality of plaintext blocks",
    },
    PrimitiveInfo {
        name: "TextbookRSA",
        category: "Broken Public-Key Scheme (Unpadded RSA)",
        status: PrimitiveStatus::Broken,
        classical_bits: "0 bits (IND-CPA / EUF-CMA broken)",
        quantum_bits: "0 bits (broken classically & by Shor)",
        known_attacks: "Deterministic encryption, multiplicative malleability, Hastad e=3 CRT broadcast, Coppersmith short-pad, Wiener small-d",
        replacement: "RSA_OAEP (encryption) / RSA_PSS (signatures), or MLKEM / MLDSA",
        broken_assumption: "Unpadded Textbook RSA is deterministic, multiplicatively malleable, and vulnerable to Hastad/Coppersmith attacks",
    },
    PrimitiveInfo {
        name: "CRC32",
        category: "Non-Cryptographic Checksum",
        status: PrimitiveStatus::Broken,
        classical_bits: "0 bits (linear over GF(2), NOT cryptographic)",
        quantum_bits: "0 bits",
        known_attacks: "Trivial algebraic collision & arbitrary forgery in O(1) via linearity over GF(2)",
        replacement: "SHA256, BLAKE3, or HMAC_SHA256",
        broken_assumption: "CRC32 is a linear error-detecting checksum with zero cryptographic collision or integrity security",
    },
    PrimitiveInfo {
        name: "Caesar",
        category: "Broken Classical Cipher (Toy)",
        status: PrimitiveStatus::Broken,
        classical_bits: "4.7 bits (26 keys) — BROKEN",
        quantum_bits: "2.3 bits — BROKEN",
        known_attacks: "Trivial 26-key brute force & chi-squared English frequency recovery (BRK-19)",
        replacement: "AES_GCM or ChaCha20",
        broken_assumption: "Caesar shift cipher has only 26 keys and is broken instantaneously by frequency analysis or brute force (BRK-19)",
    },
    PrimitiveInfo {
        name: "Vigenere",
        category: "Broken Classical Cipher (Toy)",
        status: PrimitiveStatus::Broken,
        classical_bits: "0 bits (repeating key) — BROKEN",
        quantum_bits: "0 bits — BROKEN",
        known_attacks: "Kasiski examination, Index of Coincidence key-length detection, column chi-squared key recovery (BRK-20)",
        replacement: "AES_GCM or ChaCha20 (or a true single-use One-Time Pad with |key| >= |msg|)",
        broken_assumption: "Repeating-key Vigenere leaks periodic letter frequencies and is broken by Kasiski/Friedman cryptanalysis (BRK-20)",
    },
    PrimitiveInfo {
        name: "Affine",
        category: "Broken Classical Cipher (Toy)",
        status: PrimitiveStatus::Broken,
        classical_bits: "8.3 bits (312 keys) — BROKEN",
        quantum_bits: "4.1 bits — BROKEN",
        known_attacks: "312-key brute force, frequency analysis, 2-character known-plaintext linear solve over Z_26",
        replacement: "AES_GCM or ChaCha20",
        broken_assumption: "Affine cipher over Z_26 has only 312 keys and breaks under frequency or 2-letter known-plaintext attack",
    },
    PrimitiveInfo {
        name: "Substitution",
        category: "Broken Classical Cipher (Toy)",
        status: PrimitiveStatus::Broken,
        classical_bits: "Broken (monoalphabetic frequency & bigram/trigram hill-climbing)",
        quantum_bits: "Broken classically",
        known_attacks: "Unigram/bigram/trigram frequency analysis & simulated annealing recovers key from ~50 letters",
        replacement: "AES_GCM or ChaCha20",
        broken_assumption: "Monoalphabetic substitution preserves plaintext letter frequencies and breaks under statistical cryptanalysis",
    },
    PrimitiveInfo {
        name: "Hill",
        category: "Broken Classical Cipher (Toy)",
        status: PrimitiveStatus::Broken,
        classical_bits: "0 bits (KPA linear algebra over Z_26) — BROKEN",
        quantum_bits: "0 bits — BROKEN",
        known_attacks: "Linear matrix cipher over Z_26: trivially broken by Gaussian elimination on m known plaintext-ciphertext blocks",
        replacement: "AES_GCM or ChaCha20",
        broken_assumption: "Hill cipher is purely linear over Z_26 and trivially broken by known-plaintext Gaussian elimination",
    },
    PrimitiveInfo {
        name: "RailFence",
        category: "Broken Classical Transposition Cipher (Educational / Toy)",
        status: PrimitiveStatus::Broken,
        classical_bits: "~3–5 bits (tiny rail-count keyspace) — BROKEN",
        quantum_bits: "0 bits — BROKEN",
        known_attacks: "Trivial rail-count brute force (2..N rails) and bigram/word-scoring cryptanalysis",
        replacement: "AES_GCM or ChaCha20_Poly1305",
        broken_assumption: "Rail Fence transposition cipher has a tiny keyspace and provides zero modern cryptographic security",
    },
];

/// Look up security metadata for any known stdlib primitive (modern, legacy, or broken).
pub fn lookup_primitive(name: &str) -> Option<&'static PrimitiveInfo> {
    let canonical = match name {
        "ML_KEM" | "MLKEM512" | "MLKEM768" | "MLKEM1024" | "ML_KEM_768" => "MLKEM",
        "ML_DSA" | "MLDSA44" | "MLDSA65" | "MLDSA87" | "ML_DSA_65" => "MLDSA",
        "3DES" | "TDES" | "DES3" => "TripleDES",
        "2DES" | "Double_DES" | "DES2" => "DoubleDES",
        "Rail_Fence" => "RailFence",
        "Goldwasser_Micali" => "GoldwasserMicali",
        "CBC-MAC" => "CBC_MAC",
        "AES-CMAC" => "AES_CMAC",
        "AES-GCM" => "AES_GCM",
        "AES-CTR" => "AES_CTR",
        "AES-CFB" => "AES_CFB",
        "AES-OFB" => "AES_OFB",
        "SHA_1" | "SHA-1" => "SHA1",
        "SHA_256" | "SHA-256" => "SHA256",
        "SHA_512" | "SHA-512" => "SHA512",
        "AES_128" | "AES-128" => "AES128",
        "AES_256" | "AES-256" => "AES256",
        "AES_CBC" => "AES_CBC_NoMAC",
        "Curve25519" => "X25519",
        other => other,
    };
    STDLIB_PRIMITIVES.iter().find(|p| p.name == canonical)
}

/// Exact lookup for broken or legacy primitives targeted by compiler lints and `oven bake`.
pub fn lookup_weak_or_broken_primitive(name: &str) -> Option<&'static PrimitiveInfo> {
    let canonical = match name {
        "3DES" => "TripleDES",
        "2DES" | "Double_DES" | "DES2" => "DoubleDES",
        "Rail_Fence" => "RailFence",
        "CBC-MAC" => "CBC_MAC",
        other => other,
    };
    STDLIB_PRIMITIVES
        .iter()
        .find(|p| p.name == canonical && p.status != PrimitiveStatus::Recommended)
}

/// Generic fallback metadata for wildcard `std.classical.*` or `std.legacy.*` imports.
static CLASSICAL_NAMESPACE_INFO: PrimitiveInfo = PrimitiveInfo {
    name: "std.classical",
    category: "Broken Classical Ciphers Namespace",
    status: PrimitiveStatus::Broken,
    classical_bits: "0–8 bits — BROKEN",
    quantum_bits: "0 bits — BROKEN",
    known_attacks: "Historical/educational ciphers broken by frequency analysis, Kasiski, or linear algebra",
    replacement: "AES_GCM or ChaCha20 (std.sym.AES_GCM / std.sym.ChaCha20)",
    broken_assumption: "Classical historical ciphers provide zero modern cryptographic security",
};

static LEGACY_NAMESPACE_INFO: PrimitiveInfo = PrimitiveInfo {
    name: "std.legacy",
    category: "Broken / Deprecated Legacy Primitives Namespace",
    status: PrimitiveStatus::Broken,
    classical_bits: "Broken / Deprecated",
    quantum_bits: "Broken",
    known_attacks: "Deprecated primitives (MD5, SHA1, DES, RC4, AES_ECB, TextbookRSA, TripleDES) with known practical breaks",
    replacement: "SHA256/BLAKE3, AES_GCM/ChaCha20Poly1305, RSA_OAEP/MLKEM",
    broken_assumption: "Legacy cryptographic primitives in std.legacy have known practical attacks",
};

/// Check if an attribute list contains `@allow(legacy_primitive)` or `[allow(legacy_primitive)]`.
pub fn has_allow_legacy_attr(attrs: &[Attr]) -> bool {
    attrs.iter().any(attr_allows_legacy)
}

fn attr_allows_legacy(attr: &Attr) -> bool {
    if attr.name == "allow" {
        return attr.args.iter().any(|a| is_legacy_allow_arg(&a.value.node));
    }
    if attr.name.is_empty() {
        // Bracket form: `[allow(legacy_primitive)]` parses as Expr::Call { callee: Ident("allow"), args: [Ident("legacy_primitive")] }
        for arg in &attr.args {
            if let Expr::Call { callee, args, .. } = &arg.value.node {
                if matches!(&callee.node, Expr::Ident(s) if s == "allow")
                    && args.iter().any(|a| is_legacy_allow_arg(&a.value.node))
                {
                    return true;
                }
            }
            if is_legacy_allow_arg(&arg.value.node) {
                return true;
            }
        }
    }
    false
}

fn is_legacy_allow_arg(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(s) | Expr::Str(s) => matches!(
            s.as_str(),
            "legacy_primitive" | "legacy_primitives" | "broken_primitive" | "broken_primitives"
        ),
        _ => false,
    }
}

/// Detect file-level `@allow(legacy_primitive)` or `[allow(legacy_primitive)]`
/// appearing before `level` or `import` (or as `#![allow(legacy_primitive)]`).
pub fn file_allows_legacy_primitive(source: &str) -> bool {
    let lines: Vec<&str> = source.lines().collect();
    for (idx, raw) in lines.iter().enumerate() {
        let trimmed = raw.trim();
        if trimmed.is_empty() || trimmed.starts_with("//") {
            continue;
        }
        if trimmed.contains("#![allow(legacy_primitive")
            || trimmed.contains("#![allow(broken_primitive")
        {
            return true;
        }
        let is_allow_line = trimmed == "@allow(legacy_primitive)"
            || trimmed == "[allow(legacy_primitive)]"
            || trimmed == "@allow(broken_primitive)"
            || trimmed == "[allow(broken_primitive)]";
        if is_allow_line {
            // Check the next non-empty, non-comment line.
            for next_raw in &lines[idx + 1..] {
                let next = next_raw.trim();
                if next.is_empty() || next.starts_with("//") {
                    continue;
                }
                if next.starts_with("level ")
                    || next.starts_with("import ")
                    || next.starts_with("@allow(")
                    || next.starts_with("[allow(")
                {
                    return true;
                }
                break;
            }
        }
    }
    false
}

/// Scan an entire `SourceFile` AST for imports and usages of broken or legacy primitives.
pub fn scan_legacy_primitives(ast: &SourceFile) -> Vec<LegacyPrimitiveFinding> {
    let file_allowed = file_allows_legacy_primitive(&ast.source);
    let mut findings = Vec::new();
    let mut ctx = ScanCtx {
        file_allowed,
        any_decl_allowed: false,
        any_decl_unallowed_for_prim: BTreeSet::new(),
        findings: &mut findings,
    };
    ctx.scan_top_decls(&ast.items, file_allowed, None);

    // If a file-level import wasn't directly annotated, but every usage of that primitive
    // in declarations is annotated with `@allow(legacy_primitive)` (and at least one such
    // annotated declaration exists), suppress the redundant import warning too.
    if !file_allowed && ctx.any_decl_allowed {
        let allowed_prims: BTreeSet<&'static str> = ctx
            .findings
            .iter()
            .filter(|f| !f.is_import && f.allowed_by_attr)
            .map(|f| f.primitive.name)
            .collect();
        for f in ctx.findings.iter_mut() {
            if f.is_import
                && allowed_prims.contains(f.primitive.name)
                && !ctx.any_decl_unallowed_for_prim.contains(f.primitive.name)
            {
                f.allowed_by_attr = true;
            }
        }
    }

    findings
}

struct ScanCtx<'a> {
    file_allowed: bool,
    any_decl_allowed: bool,
    any_decl_unallowed_for_prim: BTreeSet<&'static str>,
    findings: &'a mut Vec<LegacyPrimitiveFinding>,
}

impl<'a> ScanCtx<'a> {
    fn record_usage(
        &mut self,
        info: &'static PrimitiveInfo,
        span: Span,
        context: String,
        in_protocol: Option<&str>,
        is_import: bool,
        allowed: bool,
    ) {
        if !is_import && !allowed {
            self.any_decl_unallowed_for_prim.insert(info.name);
        }
        self.findings.push(LegacyPrimitiveFinding {
            primitive: info,
            span,
            context,
            in_protocol: in_protocol.map(str::to_string),
            is_import,
            allowed_by_attr: allowed,
        });
    }

    fn scan_top_decls(
        &mut self,
        decls: &[Spanned<TopDecl>],
        inherited_allow: bool,
        proto_name: Option<&str>,
    ) {
        for item in decls {
            match &item.node {
                TopDecl::Import(imports) => {
                    for imp in imports {
                        self.scan_import(imp, item.span, inherited_allow, proto_name);
                    }
                }
                TopDecl::Module { attrs, body, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    if allow && !self.file_allowed {
                        self.any_decl_allowed = true;
                    }
                    self.scan_top_decls(body, allow, proto_name);
                }
                TopDecl::Algebra { attrs, body, .. }
                | TopDecl::Scheme { attrs, body, .. }
                | TopDecl::Impl { attrs, body, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    if allow && !self.file_allowed {
                        self.any_decl_allowed = true;
                    }
                    self.scan_top_decls(body, allow, proto_name);
                }
                TopDecl::Protocol {
                    attrs,
                    name,
                    requires,
                    assuming,
                    oracles,
                    body,
                    ..
                } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    if allow && !self.file_allowed {
                        self.any_decl_allowed = true;
                    }
                    let ctx_lbl = format!("protocol `{name}`");
                    for r in requires {
                        self.scan_expr(&r.node, r.span, &ctx_lbl, Some(name), allow);
                    }
                    for a in assuming {
                        self.scan_expr(&a.node, a.span, &ctx_lbl, Some(name), allow);
                    }
                    for (_, o) in oracles {
                        self.scan_expr(&o.node, o.span, &ctx_lbl, Some(name), allow);
                    }
                    self.scan_proto_stmts(body, &ctx_lbl, Some(name), allow);
                }
                TopDecl::Functionality { attrs, name, state, body, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    if allow && !self.file_allowed {
                        self.any_decl_allowed = true;
                    }
                    let ctx_lbl = format!("functionality `{name}`");
                    for (_, e) in state {
                        self.scan_expr(&e.node, e.span, &ctx_lbl, proto_name, allow);
                    }
                    self.scan_proto_stmts(body, &ctx_lbl, proto_name, allow);
                }
                TopDecl::Fn { attrs, name, body, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    if allow && !self.file_allowed {
                        self.any_decl_allowed = true;
                    }
                    let ctx_lbl = format!("fn `{name}`");
                    self.scan_stmts(body, &ctx_lbl, proto_name, allow);
                }
                TopDecl::SBox { attrs, name, table, body, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    let ctx_lbl = format!("sbox `{name}`");
                    if let Some(tbl) = table {
                        for e in tbl {
                            self.scan_expr(&e.node, e.span, &ctx_lbl, proto_name, allow);
                        }
                    }
                    self.scan_stmts(body, &ctx_lbl, proto_name, allow);
                }
                TopDecl::Game { attrs, name, patches, body, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    let ctx_lbl = format!("game `{name}`");
                    for p in patches {
                        match &p.node {
                            GamePatch::Replace { target, replacement } => {
                                self.scan_expr(&target.node, target.span, &ctx_lbl, proto_name, allow);
                                self.scan_expr(&replacement.node, replacement.span, &ctx_lbl, proto_name, allow);
                            }
                            GamePatch::OnHandler { guard, body, .. } => {
                                if let Some(g) = guard {
                                    self.scan_expr(&g.node, g.span, &ctx_lbl, proto_name, allow);
                                }
                                self.scan_stmts(body, &ctx_lbl, proto_name, allow);
                            }
                            GamePatch::Stmt(s) => self.scan_stmt(s, p.span, &ctx_lbl, proto_name, allow),
                        }
                    }
                    self.scan_stmts(body, &ctx_lbl, proto_name, allow);
                }
                TopDecl::Simulator { attrs, name, body, .. }
                | TopDecl::Oracle { attrs, name, body, .. }
                | TopDecl::Stub { attrs, name, body, .. }
                | TopDecl::Assumption { attrs, name, body, .. }
                | TopDecl::Test { attrs, name, body, .. }
                | TopDecl::Property { attrs, name, body, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    if allow && !self.file_allowed {
                        self.any_decl_allowed = true;
                    }
                    let ctx_lbl = format!("declaration `{name}`");
                    self.scan_stmts(body, &ctx_lbl, proto_name, allow);
                }
                TopDecl::Bench { attrs, name, body } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    let ctx_lbl = format!("bench `{}`", name.as_deref().unwrap_or("anonymous"));
                    self.scan_stmts(body, &ctx_lbl, proto_name, allow);
                }
                TopDecl::Scenario { attrs, name, attacks, steps, expects, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    let ctx_lbl = format!("scenario `{name}`");
                    for atk in attacks {
                        self.scan_stmts(&atk.node.body, &ctx_lbl, proto_name, allow);
                    }
                    self.scan_stmts(steps, &ctx_lbl, proto_name, allow);
                    for e in expects {
                        self.scan_expr(&e.node, e.span, &ctx_lbl, proto_name, allow);
                    }
                }
                TopDecl::ZkTx { attrs, name, requires, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    let ctx_lbl = format!("zk_tx `{name}`");
                    self.scan_stmts(requires, &ctx_lbl, proto_name, allow);
                }
                TopDecl::Theorem { attrs, name, headers, proof, refine, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    let ctx_lbl = format!("theorem `{name}`");
                    self.scan_headers(headers, &ctx_lbl, proto_name, allow);
                    self.scan_proof(proof, &ctx_lbl, proto_name, allow);
                    self.scan_stmts(refine, &ctx_lbl, proto_name, allow);
                }
                TopDecl::Lemma { attrs, name, headers, proof, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    let ctx_lbl = format!("lemma `{name}`");
                    self.scan_headers(headers, &ctx_lbl, proto_name, allow);
                    self.scan_proof(proof, &ctx_lbl, proto_name, allow);
                }
                TopDecl::Const { name, value, .. } => {
                    let ctx_lbl = format!("const `{name}`");
                    self.scan_expr(&value.node, value.span, &ctx_lbl, proto_name, inherited_allow);
                }
                TopDecl::Stmt(s) => {
                    self.scan_stmt(s, item.span, "top-level script", proto_name, inherited_allow);
                }
                // Intentionally skip `detector` and `attack_model` bodies (they list forbidden names).
                TopDecl::Detector { .. }
                | TopDecl::AttackModel { .. }
                | TopDecl::Level(_)
                | TopDecl::SecParam { .. }
                | TopDecl::TypeAlias { .. }
                | TopDecl::Struct { .. }
                | TopDecl::Enum { .. }
                | TopDecl::Sketch { .. }
                | TopDecl::Refine { .. } => {}
            }
        }
    }

    fn scan_import(
        &mut self,
        imp: &ImportItem,
        span: Span,
        allowed: bool,
        proto_name: Option<&str>,
    ) {
        let joined = imp.path.join(".");
        let is_classical = imp.path.len() >= 2 && imp.path[0] == "std" && imp.path[1] == "classical";
        let is_legacy = imp.path.len() >= 2 && imp.path[0] == "std" && imp.path[1] == "legacy";

        if !imp.group.is_empty() {
            let mut matched_any = false;
            for sym in &imp.group {
                if let Some(info) = lookup_weak_or_broken_primitive(sym) {
                    matched_any = true;
                    self.record_usage(
                        info,
                        span,
                        format!("import `{joined}.{sym}`"),
                        proto_name,
                        true,
                        allowed,
                    );
                }
            }
            if !matched_any && (is_classical || is_legacy) {
                let info = if is_classical {
                    &CLASSICAL_NAMESPACE_INFO
                } else {
                    &LEGACY_NAMESPACE_INFO
                };
                self.record_usage(info, span, format!("import `{joined}.{{...}}`"), proto_name, true, allowed);
            }
            return;
        }

        if let Some(last) = imp.path.last() {
            if let Some(info) = lookup_weak_or_broken_primitive(last) {
                self.record_usage(info, span, format!("import `{joined}`"), proto_name, true, allowed);
                return;
            }
        }

        if is_classical {
            self.record_usage(
                &CLASSICAL_NAMESPACE_INFO,
                span,
                format!("import `{joined}`"),
                proto_name,
                true,
                allowed,
            );
        } else if is_legacy {
            self.record_usage(
                &LEGACY_NAMESPACE_INFO,
                span,
                format!("import `{joined}`"),
                proto_name,
                true,
                allowed,
            );
        }
    }

    fn scan_headers(
        &mut self,
        headers: &TheoremHeaders,
        ctx: &str,
        proto_name: Option<&str>,
        allowed: bool,
    ) {
        for r in &headers.requires {
            self.scan_expr(&r.node, r.span, ctx, proto_name, allowed);
        }
        for a in &headers.assuming {
            self.scan_expr(&a.node, a.span, ctx, proto_name, allowed);
        }
        if let Some(c) = &headers.claim {
            self.scan_expr(&c.node, c.span, ctx, proto_name, allowed);
        }
        if let Some(b) = &headers.bound {
            self.scan_expr(&b.node, b.span, ctx, proto_name, allowed);
        }
    }

    fn scan_proof(
        &mut self,
        proof: &[Spanned<ProofItem>],
        ctx: &str,
        proto_name: Option<&str>,
        allowed: bool,
    ) {
        for item in proof {
            match &item.node {
                ProofItem::Case { body, .. } => self.scan_proof(body, ctx, proto_name, allowed),
                ProofItem::Game { patches, body, .. } => {
                    for p in patches {
                        match &p.node {
                            GamePatch::Replace { target, replacement } => {
                                self.scan_expr(&target.node, target.span, ctx, proto_name, allowed);
                                self.scan_expr(&replacement.node, replacement.span, ctx, proto_name, allowed);
                            }
                            GamePatch::OnHandler { body, .. } => {
                                self.scan_stmts(body, ctx, proto_name, allowed);
                            }
                            GamePatch::Stmt(s) => self.scan_stmt(s, p.span, ctx, proto_name, allowed),
                        }
                    }
                    self.scan_stmts(body, ctx, proto_name, allowed);
                }
                ProofItem::Stmt(s) => self.scan_stmt(s, item.span, ctx, proto_name, allowed),
                _ => {}
            }
        }
    }

    fn scan_proto_stmts(
        &mut self,
        stmts: &[Spanned<ProtoStmt>],
        ctx: &str,
        proto_name: Option<&str>,
        allowed: bool,
    ) {
        for item in stmts {
            match &item.node {
                ProtoStmt::State(fields) => {
                    for (_, e) in fields {
                        self.scan_expr(&e.node, e.span, ctx, proto_name, allowed);
                    }
                }
                ProtoStmt::ManualRound { body, .. }
                | ProtoStmt::LoopRound { body, .. }
                | ProtoStmt::Phase { body, .. } => {
                    self.scan_proto_stmts(body, ctx, proto_name, allowed);
                }
                ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                    self.scan_stmts(body, ctx, proto_name, allowed);
                }
                ProtoStmt::SendArrow { msg, .. } => {
                    self.scan_expr(&msg.node, msg.span, ctx, proto_name, allowed);
                }
                ProtoStmt::Stmt(s) => self.scan_stmt(s, item.span, ctx, proto_name, allowed),
            }
        }
    }

    fn scan_stmts(
        &mut self,
        stmts: &[Spanned<Stmt>],
        ctx: &str,
        proto_name: Option<&str>,
        allowed: bool,
    ) {
        for s in stmts {
            self.scan_stmt(&s.node, s.span, ctx, proto_name, allowed);
        }
    }

    fn scan_stmt(
        &mut self,
        stmt: &Stmt,
        _span: Span,
        ctx: &str,
        proto_name: Option<&str>,
        allowed: bool,
    ) {
        match stmt {
            Stmt::Assign { value, .. } => self.scan_expr(&value.node, value.span, ctx, proto_name, allowed),
            Stmt::Sample { dist, .. } => self.scan_expr(&dist.node, dist.span, ctx, proto_name, allowed),
            Stmt::Recv { source, .. } => self.scan_expr(&source.node, source.span, ctx, proto_name, allowed),
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                self.scan_expr(&cond.node, cond.span, ctx, proto_name, allowed);
            }
            Stmt::Print(xs) | Stmt::Log(xs) => {
                for x in xs {
                    self.scan_expr(&x.node, x.span, ctx, proto_name, allowed);
                }
            }
            Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
                self.scan_expr(&e.node, e.span, ctx, proto_name, allowed);
            }
            Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
                self.scan_expr(&msg.node, msg.span, ctx, proto_name, allowed);
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                self.scan_expr(&e.node, e.span, ctx, proto_name, allowed);
            }
            Stmt::For { iter, body, .. } => {
                self.scan_expr(&iter.node, iter.span, ctx, proto_name, allowed);
                self.scan_stmts(body, ctx, proto_name, allowed);
            }
            Stmt::While { cond, body, .. } => {
                self.scan_expr(&cond.node, cond.span, ctx, proto_name, allowed);
                self.scan_stmts(body, ctx, proto_name, allowed);
            }
            Stmt::Loop { body } => self.scan_stmts(body, ctx, proto_name, allowed),
            Stmt::If { cond, then_branch, else_branch } => {
                self.scan_expr(&cond.node, cond.span, ctx, proto_name, allowed);
                self.scan_stmts(then_branch, ctx, proto_name, allowed);
                if let Some(eb) = else_branch {
                    self.scan_stmts(eb, ctx, proto_name, allowed);
                }
            }
            Stmt::Match { scrutinee, arms } => {
                self.scan_expr(&scrutinee.node, scrutinee.span, ctx, proto_name, allowed);
                for (_, body) in arms {
                    self.scan_stmts(body, ctx, proto_name, allowed);
                }
            }
            _ => {}
        }
    }

    fn scan_expr(
        &mut self,
        expr: &Expr,
        span: Span,
        ctx: &str,
        proto_name: Option<&str>,
        allowed: bool,
    ) {
        match expr {
            Expr::Ident(name) => {
                if let Some(info) = lookup_weak_or_broken_primitive(name) {
                    self.record_usage(info, span, ctx.to_string(), proto_name, false, allowed);
                }
            }
            Expr::Field { base, field } => {
                if let Some(info) = lookup_weak_or_broken_primitive(field) {
                    self.record_usage(info, span, ctx.to_string(), proto_name, false, allowed);
                }
                self.scan_expr(&base.node, base.span, ctx, proto_name, allowed);
            }
            Expr::Call { callee, using, args } => {
                self.scan_expr(&callee.node, callee.span, ctx, proto_name, allowed);
                for (_, e) in using {
                    self.scan_expr(&e.node, e.span, ctx, proto_name, allowed);
                }
                for a in args {
                    self.scan_expr(&a.value.node, a.value.span, ctx, proto_name, allowed);
                }
            }
            Expr::Unary { expr, .. }
            | Expr::InlineSample(expr)
            | Expr::Card(expr)
            | Expr::Prob(expr) => {
                self.scan_expr(&expr.node, expr.span, ctx, proto_name, allowed);
            }
            Expr::Binary { lhs, rhs, .. } => {
                self.scan_expr(&lhs.node, lhs.span, ctx, proto_name, allowed);
                self.scan_expr(&rhs.node, rhs.span, ctx, proto_name, allowed);
            }
            Expr::Index { base, index } => {
                self.scan_expr(&base.node, base.span, ctx, proto_name, allowed);
                self.scan_expr(&index.node, index.span, ctx, proto_name, allowed);
            }
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
                for x in xs {
                    self.scan_expr(&x.node, x.span, ctx, proto_name, allowed);
                }
            }
            Expr::Map(pairs) => {
                for (k, v) in pairs {
                    self.scan_expr(&k.node, k.span, ctx, proto_name, allowed);
                    self.scan_expr(&v.node, v.span, ctx, proto_name, allowed);
                }
            }
            Expr::ListComp { elem, iter, filter, .. }
            | Expr::SetComp { elem, iter, filter, .. } => {
                self.scan_expr(&elem.node, elem.span, ctx, proto_name, allowed);
                self.scan_expr(&iter.node, iter.span, ctx, proto_name, allowed);
                if let Some(f) = filter {
                    self.scan_expr(&f.node, f.span, ctx, proto_name, allowed);
                }
            }
            Expr::Lambda { body: LambdaBody::Expr(e), .. } => {
                self.scan_expr(&e.node, e.span, ctx, proto_name, allowed);
            }
            Expr::Lambda { body: LambdaBody::Block(stmts), .. } => {
                self.scan_stmts(stmts, ctx, proto_name, allowed);
            }
            Expr::IfExpr { cond, then_expr, else_expr } => {
                self.scan_expr(&cond.node, cond.span, ctx, proto_name, allowed);
                self.scan_expr(&then_expr.node, then_expr.span, ctx, proto_name, allowed);
                self.scan_expr(&else_expr.node, else_expr.span, ctx, proto_name, allowed);
            }
            Expr::Realizes { proto, func } => {
                self.scan_expr(&proto.node, proto.span, ctx, proto_name, allowed);
                self.scan_expr(&func.node, func.span, ctx, proto_name, allowed);
            }
            _ => {}
        }
    }
}
