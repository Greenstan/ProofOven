import fs from 'node:fs'
import path from 'node:path'
import type { Highlighter } from 'shiki'
import type { ImplLayer, StdlibImplementation } from './docs-types'
import { highlightOvenCode } from './oven-highlight.ts'

interface StdlibSourceSpec {
  id: string
  title: string
  layer: ImplLayer
  repoPath: string
  moduleNotes: string
  certifiedL3?: boolean
  /** Read entire file (used for concise Layer-1 .oven modules) */
  fullFile?: boolean
  /** Start line anchor regex (1-indexed line where match occurs) */
  startMatch?: RegExp
  /** Optional exclusive end line anchor regex (stops on the line before this match) */
  endMatch?: RegExp
  /** Optional inclusive line cap (defaults to 110 for rust-l0, unlimited for oven-l1) */
  maxLines?: number
}

const LAYER1_LABEL = 'Layer 1 · Self-Hosted .oven (L3 Certified)'
const LAYER0_LABEL = 'Layer 0 · Safe Rust Kernel'

const STDLIB_SPECS: StdlibSourceSpec[] = [
  // =========================================================================
  // Layer 1 · Self-Hosted .oven Modules (L3 Certified)
  // =========================================================================
  {
    id: 'HMAC_SHA256',
    title: 'HMAC_SHA256',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/hmac_sha256.oven',
    moduleNotes: 'RFC 2104 / RFC 4231 HMAC over Layer-0 SHA256 with L3 PRF proof',
    certifiedL3: true,
    fullFile: true,
  },
  {
    id: 'AES_Modes',
    title: 'AES_CTR / AES_OFB / AES_CFB',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/aes_modes.oven',
    moduleNotes: 'NIST SP 800-38A CTR, OFB, and CFB-128 modes over Layer-0 AES128',
    certifiedL3: true,
    startMatch: /^\/\/ ProofOven Layer-1/,
    endMatch: /^fn cmac_dbl\(/,
  },
  {
    id: 'AES_CTR',
    title: 'AES_CTR',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/aes_modes.oven',
    moduleNotes: 'NIST SP 800-38A Counter Mode over Layer-0 AES128',
    certifiedL3: true,
    startMatch: /^fn aes_ctr_crypt\(/,
    endMatch: /^fn aes_ofb_crypt\(/,
  },
  {
    id: 'AES_OFB',
    title: 'AES_OFB',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/aes_modes.oven',
    moduleNotes: 'NIST SP 800-38A Output Feedback Mode over Layer-0 AES128',
    certifiedL3: true,
    startMatch: /^fn aes_ofb_crypt\(/,
    endMatch: /^fn aes_cfb_crypt\(/,
  },
  {
    id: 'AES_CFB',
    title: 'AES_CFB',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/aes_modes.oven',
    moduleNotes: 'NIST SP 800-38A Cipher Feedback Mode (128-bit) over Layer-0 AES128',
    certifiedL3: true,
    startMatch: /^fn aes_cfb_crypt\(/,
    endMatch: /^fn cmac_dbl\(/,
  },
  {
    id: 'AES_CMAC',
    title: 'AES_CMAC',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/aes_modes.oven',
    moduleNotes: 'NIST SP 800-38B / RFC 4493 Cipher-Based MAC over Layer-0 AES128',
    certifiedL3: true,
    startMatch: /^fn cmac_dbl\(/,
  },
  {
    id: 'Shamir',
    title: 'Shamir Secret Sharing',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/shamir.oven',
    moduleNotes: 'Threshold (t, n) secret sharing over F_p with L3 perfect privacy proof',
    certifiedL3: true,
    fullFile: true,
  },
  {
    id: 'ElGamal',
    title: 'ElGamal Encryption',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/elgamal.oven',
    moduleNotes: 'Exponential ElGamal over Ristretto255 / P256 with L3 DDH IND-CPA proof',
    certifiedL3: true,
    fullFile: true,
  },
  {
    id: 'Rabin',
    title: 'Rabin Trapdoor Permutation',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/rabin_gm_paillier.oven',
    moduleNotes: 'Blum-integer squaring trapdoor permutation over Layer-0 modular arithmetic',
    certifiedL3: true,
    startMatch: /^\/\/ --- Rabin Trapdoor Permutation ---/,
    endMatch: /^\/\/ --- Goldwasser-Micali/,
  },
  {
    id: 'GoldwasserMicali',
    title: 'GoldwasserMicali PKE',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/rabin_gm_paillier.oven',
    moduleNotes: 'Quadratic Residuosity XOR-homomorphic PKE in pure .oven',
    certifiedL3: true,
    startMatch: /^\/\/ --- Goldwasser-Micali/,
    endMatch: /^\/\/ --- Paillier/,
  },
  {
    id: 'Paillier',
    title: 'Paillier Homomorphic PKE',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/rabin_gm_paillier.oven',
    moduleNotes: 'Decisional Composite Residuosity additively homomorphic PKE with L3 theorem',
    certifiedL3: true,
    startMatch: /^\/\/ --- Paillier/,
  },
  {
    id: 'RSA_OAEP',
    title: 'RSA_OAEP (RFC 8017)',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/rsa_padding.oven',
    moduleNotes: 'RFC 8017 Section 7.1 RSAES-OAEP with MGF1-SHA256 in pure .oven',
    certifiedL3: true,
    startMatch: /^\/\/ ProofOven Layer-1/,
    endMatch: /^fn rsa_pss_sign\(/,
  },
  {
    id: 'RSA_PSS',
    title: 'RSA_PSS (RFC 8017)',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/rsa_padding.oven',
    moduleNotes: 'RFC 8017 Sections 8.1/9.1 RSASSA-PSS with MGF1-SHA256 and L3 proof',
    certifiedL3: true,
    startMatch: /^fn rsa_pss_sign\(/,
  },
  {
    id: 'RSA_OAEP_PSS',
    title: 'RSA_OAEP & RSA_PSS (RFC 8017)',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/rsa_padding.oven',
    moduleNotes: 'Complete RFC 8017 RSAES-OAEP and RSASSA-PSS padding over Layer-0 mod_pow',
    certifiedL3: true,
    fullFile: true,
  },
  {
    id: 'VDF',
    title: 'VDF (Wesolowski 2019)',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/frontier_modes.oven',
    moduleNotes: 'Wesolowski Verifiable Delay Function over Layer-0 repeated squaring',
    certifiedL3: true,
    startMatch: /^\/\/ 1\. Wesolowski/,
    endMatch: /^\/\/ 2\. Rivest-Shamir-Wagner/,
  },
  {
    id: 'TLP',
    title: 'TLP (Rivest-Shamir-Wagner 1996)',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/frontier_modes.oven',
    moduleNotes: 'Time-Lock Puzzle with sequential unlock and trapdoor shortcut',
    certifiedL3: true,
    startMatch: /^\/\/ 2\. Rivest-Shamir-Wagner/,
    endMatch: /^\/\/ 3\. Schnorr Adaptor/,
  },
  {
    id: 'AdaptorSig',
    title: 'AdaptorSig (Ristretto255 Schnorr)',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/frontier_modes.oven',
    moduleNotes: 'Schnorr adaptor pre-signing, verification, adaptation, and witness extraction',
    certifiedL3: true,
    startMatch: /^\/\/ 3\. Schnorr Adaptor/,
    endMatch: /^\/\/ 4\. Complete-Subtree/,
  },
  {
    id: 'BroadcastEnc',
    title: 'BroadcastEnc (NNL01 Complete-Subtree)',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/frontier_modes.oven',
    moduleNotes: 'Public-key NNL01 Complete-Subtree subset-cover broadcast encryption over Ristretto255',
    certifiedL3: true,
    startMatch: /^\/\/ 4\. Complete-Subtree/,
    endMatch: /^\/\/ 5\. PLBE Index-Hiding/,
  },
  {
    id: 'TraitorTracing',
    title: 'TraitorTracing (PLBE / BSW06)',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/frontier_modes.oven',
    moduleNotes: 'PLBE index-hiding traitor tracing with black-box binary-search tracing and L3 proof',
    certifiedL3: true,
    startMatch: /^\/\/ 5\. PLBE Index-Hiding/,
  },
  {
    id: 'PSI',
    title: 'std.proto.PSI',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/protocols.oven',
    moduleNotes: 'Diffie-Hellman Private Set Intersection protocol with inline L3 DDH proof',
    certifiedL3: true,
    startMatch: /^\/\/ 1\. std\.proto\.PSI\b/,
    endMatch: /^\/\/ 2\. std\.proto\.PSI_CA\b/,
  },
  {
    id: 'PSI_CA',
    title: 'std.proto.PSI_CA',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/protocols.oven',
    moduleNotes: 'Diffie-Hellman Private Set Intersection Cardinality with inline L3 proof',
    certifiedL3: true,
    startMatch: /^\/\/ 2\. std\.proto\.PSI_CA\b/,
    endMatch: /^\/\/ 3\. std\.proto\.PSI_SUM\b/,
  },
  {
    id: 'PSI_SUM',
    title: 'std.proto.PSI_SUM',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/protocols.oven',
    moduleNotes: 'Private Set Intersection Sum using DDH blinding and Paillier encryption',
    certifiedL3: true,
    startMatch: /^\/\/ 3\. std\.proto\.PSI_SUM\b/,
    endMatch: /^\/\/ 4\. std\.proto\.OT\b/,
  },
  {
    id: 'OT',
    title: 'std.proto.OT (Chou-Orlandi)',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/protocols.oven',
    moduleNotes: 'Chou-Orlandi 1-out-of-2 Oblivious Transfer with inline L3 CDH proof',
    certifiedL3: true,
    startMatch: /^\/\/ 4\. std\.proto\.OT\b/,
    endMatch: /^\/\/ 5\. std\.proto\.NSL\b/,
  },
  {
    id: 'NSL',
    title: 'std.proto.NSL',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/protocols.oven',
    moduleNotes: 'Needham-Schroeder-Lowe mutual authentication protocol with L3 IND-CCA2 proof',
    certifiedL3: true,
    startMatch: /^\/\/ 5\. std\.proto\.NSL\b/,
    endMatch: /^\/\/ 6\. std\.proto\.TLS13\b/,
  },
  {
    id: 'TLS13',
    title: 'std.proto.TLS13',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/protocols.oven',
    moduleNotes: 'RFC 8446 ephemeral DH handshake with transcript-bound Finished MACs and L3 proof',
    certifiedL3: true,
    startMatch: /^\/\/ 6\. std\.proto\.TLS13\b/,
  },

  // =========================================================================
  // Layer 0 · Safe Rust Kernel Slices (`#![forbid(unsafe_code)]`)
  // =========================================================================
  // --- Hashing, Oracles & Tracing ---
  {
    id: 'SHA256',
    title: 'SHA256 (FIPS 180-4)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/crypto.rs',
    moduleNotes: 'Layer-0 SHA-256 dispatch with optional per-round trace hook',
    startMatch: /^\s*"SHA256" => \(\|\| \{/,
    endMatch: /^\s*"SHA3_256" =>/,
    maxLines: 60,
  },
  {
    id: 'SHA256_trace',
    title: 'SHA256_trace (64-Round Compression Inspector)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/trace_primitives.rs',
    moduleNotes: 'Instrumented FIPS 180-4 compression emitting all 64 round states (a..h)',
    startMatch: /^pub fn sha256_trace_raw\(/,
    endMatch: /^pub fn trace_sha256_to_session\(/,
    maxLines: 95,
  },
  {
    id: 'SHA3_256',
    title: 'SHA3_256 (FIPS 202 Keccak-f[1600])',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/crypto.rs',
    moduleNotes: 'Pure-Rust Keccak-f[1600] sponge permutation and SHA3-256 / SHAKE XOFs',
    startMatch: /^\/\/ Pure-Rust SHA3-256/,
    endMatch: /^pub fn shake256_xof\(/,
    maxLines: 115,
  },
  {
    id: 'BLAKE3',
    title: 'BLAKE3',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/crypto.rs',
    moduleNotes: 'Layer-0 BLAKE3 cryptographic hash kernel',
    startMatch: /^\s*"BLAKE3" => \(\|\| \{/,
    endMatch: /^\s*"ChaCha20\.encrypt"/,
    maxLines: 40,
  },
  {
    id: 'Poseidon2',
    title: 'Poseidon2 (Goldilocks t=8)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/crypto.rs',
    moduleNotes: 'Concrete Goldilocks (p = 2^64 - 2^32 + 1) Poseidon2 permutation and sponge',
    startMatch: /^pub fn poseidon2_permute\(/,
    endMatch: /^fn poseidon2_parse_inputs\(/,
    maxLines: 110,
  },
  {
    id: 'RandomOracle',
    title: 'RandomOracle (ROM)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/crypto.rs',
    moduleNotes: 'Stateful deterministic lazy-sampled Random Oracle backed by BLAKE3',
    startMatch: /^\/\/ Stateful deterministic RandomOracle/,
    endMatch: /^fn sha256_bytes\(/,
    maxLines: 45,
  },
  {
    id: 'merkle_root',
    title: 'merkle_root (BLAKE3 Merkle Tree)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/math.rs',
    moduleNotes: 'Vectorized BLAKE3 Merkle tree root computation with optional GPU dispatch',
    startMatch: /^\s*"merkle_root" => \(\|\| \{/,
    endMatch: /^\s*"batch_ec_mul" =>/,
    maxLines: 55,
  },

  // --- Symmetric Ciphers & AEAD ---
  {
    id: 'AES128',
    title: 'AES128 (FIPS 197)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/crypto.rs',
    moduleNotes: 'Layer-0 AES-128 block cipher encrypt/decrypt with round-tracing support',
    startMatch: /^\s*"AES128\.encrypt" => \(\|\| \{/,
    endMatch: /^\s*"AES_GCM\.encrypt"/,
    maxLines: 75,
  },
  {
    id: 'AES128_trace',
    title: 'AES128_trace (10-Round State Inspector)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/trace_primitives.rs',
    moduleNotes: 'Instrumented AES-128 SubBytes, ShiftRows, MixColumns, and AddRoundKey trace',
    startMatch: /^pub fn aes128_trace_raw\(/,
    endMatch: /^pub fn trace_aes128_to_session\(/,
    maxLines: 70,
  },
  {
    id: 'AES_GCM',
    title: 'AES_GCM (NIST SP 800-38D)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/crypto.rs',
    moduleNotes: 'Constant-time AES-128-GCM authenticated encryption with GHASH verification',
    startMatch: /^fn aes128_gcm_encrypt\(/,
    endMatch: /^fn chacha20_poly1305_tag\(/,
    maxLines: 95,
  },
  {
    id: 'ChaCha20',
    title: 'ChaCha20 (RFC 8439)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/crypto.rs',
    moduleNotes: 'Pure-Rust RFC 8439 Section 2.4.2 ChaCha20 quarter-round and stream cipher',
    startMatch: /^\/\/ Pure-Rust ChaCha20/,
    endMatch: /^\/\/ Pure-Rust HMAC-SHA256/,
    maxLines: 90,
  },
  {
    id: 'ChaCha20_trace',
    title: 'ChaCha20_trace (20-Round ARX Inspector)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/trace_primitives.rs',
    moduleNotes: 'Instrumented RFC 8439 ChaCha20 block trace capturing all 10 double-rounds',
    startMatch: /^fn chacha_qr\(/,
    endMatch: /^\/\/ ={4,}\s*$/,
    maxLines: 80,
  },
  {
    id: 'ChaCha20_Poly1305',
    title: 'ChaCha20_Poly1305 (RFC 8439 AEAD)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/crypto.rs',
    moduleNotes: 'RFC 8439 Section 2.8.2 ChaCha20-Poly1305 authenticated encryption kernel',
    startMatch: /^fn chacha20_poly1305_tag\(/,
    endMatch: /^fn aes128_cmac\(/,
    maxLines: 75,
  },
  {
    id: 'SPECK',
    title: 'SPECK (32/64, 64/128, 128/128)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/pk_sym_extra.rs',
    moduleNotes: 'Pure-Rust SPECK ARX block cipher family (Beaulieu et al. 2013)',
    startMatch: /^\/\/ 3\. SPECK ARX Block Cipher/,
    endMatch: /^pub fn speck32_round\(/,
    maxLines: 100,
  },
  {
    id: 'Ascon',
    title: 'Ascon (NIST SP 800-232 AEAD128 & Hash256)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/pk_sym_extra.rs',
    moduleNotes: 'Pure-Rust 320-bit Ascon-p permutation, Ascon-AEAD128, and Ascon-Hash256',
    startMatch: /^\/\/ 4\. Ascon \(NIST SP 800-232/,
    endMatch: /^pub fn ascon_aead128_decrypt\(/,
    maxLines: 115,
  },

  // --- Elliptic Curves & Hard-Core Predicates ---
  {
    id: 'P256',
    title: 'P256 (NIST P-256 Constant-Time Kernel)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/crypto.rs',
    moduleNotes: 'Constant-time complete P-256 projective arithmetic (Renes-Costello-Batina 2015)',
    startMatch: /^\/\/ Constant-Time Complete P-256/,
    endMatch: /^fn p256_base_table\(/,
    maxLines: 105,
  },
  {
    id: 'Ristretto255',
    title: 'Ristretto255 (RFC 9496 Prime-Order Group)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/crypto.rs',
    moduleNotes: 'Stack-allocated constant-time Ed25519 / Ristretto255 extended coordinates',
    startMatch: /^fn ed_mul_base\(/,
    endMatch: /^fn ed_affine_to_be_bytes\(/,
    maxLines: 80,
  },
  {
    id: 'BLS12_381',
    title: 'BLS12_381 (Type-3 Bilinear Pairing)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/crypto.rs',
    moduleNotes: 'Concrete ark-bls12-381 G1/G2/GT arithmetic, hash-to-G1, and optimal Ate pairing',
    startMatch: /^pub fn make_bls_g1_point\(/,
    endMatch: /^pub fn ec_curve_name\(/,
    maxLines: 115,
  },
  {
    id: 'batch_ec_mul',
    title: 'batch_ec_mul (Vectorized EC Scalar Mul)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/math.rs',
    moduleNotes: 'Batch fixed-base scalar multiplication over P256 and Ristretto255',
    startMatch: /^\s*"batch_ec_mul" => \(\|\| \{/,
    endMatch: /^\s*"push" \| "append" =>/,
    maxLines: 70,
  },
  {
    id: 'goldreich_levin_bit',
    title: 'goldreich_levin_bit (Hard-Core Predicate)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/crypto.rs',
    moduleNotes: 'GF(2) inner-product Goldreich-Levin hard-core bit predicate',
    startMatch: /^fn goldreich_levin_bit_eval\(/,
    endMatch: /^pub fn call\(/,
    maxLines: 65,
  },

  // --- Post-Quantum ---
  {
    id: 'MLKEM',
    title: 'MLKEM (NIST FIPS 203)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/crypto.rs',
    moduleNotes: 'FIPS 203 ML-KEM-512/768/1024 keygen, FO encaps, and implicit-rejection decaps',
    startMatch: /^pub fn mlkem_keygen_deterministic\(/,
    endMatch: /^\/\/ Concrete Ristretto255 SigmaBullets/,
    maxLines: 115,
  },
  {
    id: 'NTT_trace',
    title: 'NTT_trace (FIPS 203 Butterfly Inspector)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/trace_primitives.rs',
    moduleNotes: '7-layer Cooley-Tukey NTT trace over Z_3329[X]/(X^256 + 1)',
    startMatch: /^fn ntt_trace_value\(/,
    endMatch: /^pub fn call\(/,
    maxLines: 70,
  },

  // --- ZKP & Frontier Layer-0 ---
  {
    id: 'SigmaBullets',
    title: 'SigmaBullets (Ristretto255 Schnorr + IPA)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/crypto.rs',
    moduleNotes: 'Concrete Ristretto255 Pedersen commitments and Bulletproofs-style IPA prover',
    startMatch: /^pub fn sigma_prove_ipa\(/,
    endMatch: /^pub fn sigma_verify_ipa\(/,
    maxLines: 105,
  },
  {
    id: 'IPFE',
    title: 'IPFE (ABDP15 Inner-Product FE)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/frontier.rs',
    moduleNotes: 'DDH Inner-Product Functional Encryption over Ristretto255 with BSGS recovery',
    startMatch: /^fn ipfe_setup\(/,
    endMatch: /^\/\/ 4\. ABE/,
    maxLines: 115,
  },
  {
    id: 'ABE',
    title: 'ABE (BSW07 Threshold CP-ABE)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/frontier.rs',
    moduleNotes: 'Collusion-resistant threshold CP-ABE over BLS12-381 Type-3 pairings',
    startMatch: /^fn abe_setup\(/,
    endMatch: /^fn abe_decrypt\(/,
    maxLines: 115,
  },
  {
    id: 'PuncturedPRF',
    title: 'PuncturedPRF (128-Level GGM Tree)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/frontier.rs',
    moduleNotes: 'SHA-256 GGM binary-tree copath punctured pseudorandom function',
    startMatch: /^fn pprf_eval_raw\(/,
    endMatch: /^fn io_key_digest\(/,
    maxLines: 100,
  },
  {
    id: 'iO',
    title: 'iO (Circuit Model & Sahai-Waters PKE)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/frontier.rs',
    moduleNotes: 'Executable obfuscation harness and Sahai-Waters punctured-PRF PKE',
    startMatch: /^fn io_obfuscate\(/,
    endMatch: /^\/\/ 6\. VDF/,
    maxLines: 115,
  },
  {
    id: 'FROST',
    title: 'FROST (RFC 9591 Threshold Schnorr)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/frontier.rs',
    moduleNotes: '2-round commitment-binding threshold Schnorr signatures over Ristretto255',
    startMatch: /^fn frost_sign_share\(/,
    endMatch: /^fn frost_verify\(/,
    maxLines: 110,
  },
  {
    id: 'PathORAM',
    title: 'PathORAM (Stefanov et al. 2013)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/frontier.rs',
    moduleNotes: 'Binary-tree Path ORAM with stash, leaf remapping, and greedy path eviction',
    startMatch: /^fn oram_init\(/,
    endMatch: /^\/\/ Builtin Dispatch Entry Point/,
    maxLines: 115,
  },

  // --- Classical Ciphers (`std.classical.*`) ---
  {
    id: 'Caesar',
    title: 'std.classical.Caesar',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/legacy.rs',
    moduleNotes: 'Educational shift cipher over Z_26 (broken: 26-key space)',
    startMatch: /^fn caesar_transform\(/,
    endMatch: /^fn parse_vigenere_key\(/,
    maxLines: 30,
  },
  {
    id: 'Vigenere',
    title: 'std.classical.Vigenere',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/legacy.rs',
    moduleNotes: 'Polyalphabetic shift cipher over Z_26 (broken: Kasiski / IoC)',
    startMatch: /^fn vigenere_transform\(/,
    endMatch: /^fn affine_transform\(/,
    maxLines: 55,
  },
  {
    id: 'Affine',
    title: 'std.classical.Affine',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/legacy.rs',
    moduleNotes: 'Affine cipher (a*x + b mod 26) over Z_26',
    startMatch: /^fn affine_transform\(/,
    endMatch: /^fn substitution_transform\(/,
    maxLines: 65,
  },
  {
    id: 'Substitution',
    title: 'std.classical.Substitution',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/legacy.rs',
    moduleNotes: 'Monoalphabetic permutation cipher over Z_26',
    startMatch: /^fn substitution_transform\(/,
    endMatch: /^fn hill_transform\(/,
    maxLines: 80,
  },
  {
    id: 'Hill',
    title: 'std.classical.Hill',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/legacy.rs',
    moduleNotes: 'Matrix-multiplication block cipher over Z_26',
    startMatch: /^fn hill_transform\(/,
    endMatch: /^fn otp_xor\(/,
    maxLines: 75,
  },
  {
    id: 'OTP',
    title: 'std.sym.OTP (One-Time Pad)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/legacy.rs',
    moduleNotes: 'Information-theoretic bytewise XOR Vernam cipher',
    startMatch: /^fn otp_xor\(/,
    endMatch: /^\/\/ Genuine FIPS 46-3 DES/,
    maxLines: 25,
  },
  {
    id: 'RailFence',
    title: 'std.classical.RailFence',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/legacy.rs',
    moduleNotes: 'Zig-zag transposition cipher (broken: small keyspace)',
    startMatch: /^fn rail_fence_indices\(/,
    endMatch: /^fn cbc_mac_aes128\(/,
    maxLines: 85,
  },

  // --- Legacy & Broken Primitives (`std.legacy.*`) ---
  {
    id: 'DES',
    title: 'std.legacy.DES (FIPS 46-3)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/legacy.rs',
    moduleNotes: '16-round Feistel DES with 56-bit key (broken: brute-forceable)',
    startMatch: /^fn des_permute\(/,
    endMatch: /^pub fn triple_des_block\(/,
    maxLines: 65,
  },
  {
    id: 'DoubleDES',
    title: 'std.legacy.DoubleDES',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/legacy.rs',
    moduleNotes: '2-key cascade DES vulnerable to Meet-in-the-Middle (BRK-19)',
    startMatch: /^\s*"std\.legacy\.DoubleDES\.encrypt"/,
    endMatch: /^\s*"std\.legacy\.TripleDES\.encrypt"/,
    maxLines: 45,
  },
  {
    id: 'TripleDES',
    title: 'std.legacy.TripleDES (3DES-EDE)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/legacy.rs',
    moduleNotes: 'Deprecated NIST SP 800-67 EDE 3DES (64-bit block, Sweet32)',
    startMatch: /^pub fn triple_des_block\(/,
    endMatch: /^\/\/ Genuine RFC 6229 RC4/,
    maxLines: 35,
  },
  {
    id: 'RC4',
    title: 'std.legacy.RC4 (RFC 6229)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/legacy.rs',
    moduleNotes: 'KSA + PRGA RC4 stream cipher (broken: keystream biases)',
    startMatch: /^\/\/ Genuine RFC 6229 RC4/,
    endMatch: /^\/\/ Genuine RFC 1321 MD5/,
    maxLines: 40,
  },
  {
    id: 'AES_ECB',
    title: 'std.legacy.AES_ECB',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/legacy.rs',
    moduleNotes: 'Unauthenticated deterministic ECB mode (broken: leaks block equality)',
    startMatch: /^fn aes128_ecb_apply\(/,
    endMatch: /^fn aes128_cbc_nomac_encrypt\(/,
    maxLines: 30,
  },
  {
    id: 'AES_CBC_NoMAC',
    title: 'std.legacy.AES_CBC_NoMAC',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/legacy.rs',
    moduleNotes: 'PKCS#7 padded AES-CBC without authentication (padding oracle risk)',
    startMatch: /^fn aes128_cbc_nomac_encrypt\(/,
    endMatch: /^fn rail_fence_indices\(/,
    maxLines: 80,
  },
  {
    id: 'CBC_MAC',
    title: 'std.legacy.CBC_MAC',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/legacy.rs',
    moduleNotes: 'Raw un-prefixed AES-128 CBC-MAC (broken: variable-length forgery)',
    startMatch: /^fn cbc_mac_aes128\(/,
    endMatch: /^\/\/ Builtin Dispatch/,
    maxLines: 40,
  },
  {
    id: 'MD5',
    title: 'std.legacy.MD5 (RFC 1321)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/legacy.rs',
    moduleNotes: 'RFC 1321 MD5 compression function (broken: practical collisions)',
    startMatch: /^pub fn md5_bytes\(/,
    endMatch: /^\/\/ Genuine FIPS 180-4 SHA-1/,
    maxLines: 65,
  },
  {
    id: 'SHA1',
    title: 'std.legacy.SHA1 (FIPS 180-4)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/legacy.rs',
    moduleNotes: 'FIPS 180-4 SHA-1 hash function (broken: SHAttered collision)',
    startMatch: /^pub fn sha1_bytes\(/,
    endMatch: /^\/\/ Standard IEEE 802\.3 CRC-32/,
    maxLines: 70,
  },
  {
    id: 'CRC32',
    title: 'std.legacy.CRC32 (IEEE 802.3)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/legacy.rs',
    moduleNotes: 'Linear non-cryptographic CRC-32 checksum over GF(2)',
    startMatch: /^pub fn crc32_ieee\(/,
    endMatch: /^\/\/ Legacy AES Modes/,
    maxLines: 25,
  },
  {
    id: 'TextbookRSA',
    title: 'std.legacy.TextbookRSA',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/legacy.rs',
    moduleNotes: 'Unpadded deterministic m^e mod n RSA (broken: malleable, Hastad, small-e)',
    startMatch: /^\s*"std\.legacy\.TextbookRSA\.encrypt"/,
    maxLines: 30,
  },

  // --- Foundations: Math, Algebra, Distributions, Bytes & Text ---
  {
    id: 'std_math',
    title: 'std.math (Number Theory)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/math.rs',
    moduleNotes: 'Exact BigInt egcd, modular inverse, modular exponentiation, and CRT',
    startMatch: /^pub fn egcd_big\(/,
    endMatch: /^pub fn is_prime_big\(/,
    maxLines: 105,
  },
  {
    id: 'GF2n',
    title: 'GF(2^n) Binary Extension Fields',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/math.rs',
    moduleNotes: 'Polynomial carryless multiplication, inversion, and exponentiation in GF(2^n)',
    startMatch: /^pub fn gf_mul_u8\(/,
    endMatch: /^pub fn gf_rotl\(/,
    maxLines: 115,
  },
  {
    id: 'std_linalg',
    title: 'std.linalg (Finite-Field Linear Algebra)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/math.rs',
    moduleNotes: 'Exact Gaussian elimination, determinants over GF(2^n), and matrix multiplication',
    startMatch: /^fn det_gf\(/,
    endMatch: /^fn reshape_recursive\(/,
    maxLines: 90,
  },
  {
    id: 'std_poly',
    title: 'std.poly (Polynomials, Lagrange & NTT)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/math.rs',
    moduleNotes: 'Horner evaluation, Lagrange interpolation mod p, and FIPS 203 NTT/INTT',
    startMatch: /^pub fn poly_eval_mod\(/,
    endMatch: /^pub fn call\(/,
    maxLines: 95,
  },
  {
    id: 'std_dist',
    title: 'std.dist (Cryptographic Distributions)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/dist.rs',
    moduleNotes: 'Uniform, Bernoulli, FIPS 203 CBD, and discrete Gaussian samplers over ChaCha20Rng',
    startMatch: /^fn sample_cbd\(/,
    endMatch: /^pub fn call\(/,
    maxLines: 95,
  },
  {
    id: 'std_bytes',
    title: 'std.bytes (Serialization & Transcript Framing)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/text_bytes.rs',
    moduleNotes: 'Big-endian integer codecs, XOR slices, and length-prefixed transcript encoding',
    startMatch: /^\s*"to_bytes_be" => \(\|\| \{/,
    endMatch: /^\s*"Alpha26\.encode"/,
    maxLines: 115,
  },
  {
    id: 'std_text',
    title: 'std.text (Hex, Alpha26, UTF-8 Codecs)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/text_bytes.rs',
    moduleNotes: 'Hexadecimal and Z_26 classical alphabet encoding and decoding',
    startMatch: /^pub fn hex_encode\(/,
    endMatch: /^pub fn alpha26_namespace\(/,
    maxLines: 75,
  },
  {
    id: 'std_io',
    title: 'std.io (Sandboxed Vector I/O)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/text_bytes.rs',
    moduleNotes: 'Workspace-sandboxed test-vector file I/O (rejected in formal proof contexts)',
    startMatch: /^fn resolve_and_check_io_path\(/,
    endMatch: /^pub fn hex_encode\(/,
    maxLines: 50,
  },
]

function extractSlice(
  absPath: string,
  spec: StdlibSourceSpec,
): { code: string; startLine: number; endLine: number } {
  const raw = fs.readFileSync(absPath, 'utf8').replace(/\r\n/g, '\n')
  const lines = raw.split('\n')
  // Trim trailing empty newline element if file ends with \n
  if (lines.length > 1 && lines[lines.length - 1] === '') {
    lines.pop()
  }

  if (spec.fullFile) {
    return {
      code: lines.join('\n'),
      startLine: 1,
      endLine: lines.length,
    }
  }

  let startIdx = 0
  if (spec.startMatch) {
    const found = lines.findIndex((l) => spec.startMatch!.test(l))
    if (found >= 0) {
      startIdx = found
    }
  }

  let endIdx = lines.length - 1
  if (spec.endMatch) {
    for (let i = startIdx + 1; i < lines.length; i++) {
      // Support both single-line and two-line anchor patterns
      const pair = i + 1 < lines.length ? `${lines[i]}\n${lines[i + 1]}` : lines[i]
      if (spec.endMatch.test(lines[i]) || spec.endMatch.test(pair)) {
        endIdx = i - 1
        break
      }
    }
  }

  const cap = spec.maxLines ?? (spec.layer === 'rust-l0' ? 115 : lines.length)
  if (endIdx - startIdx + 1 > cap) {
    endIdx = startIdx + cap - 1
  }

  // Trim trailing blank lines and trailing separator comment banners
  while (
    endIdx > startIdx &&
    (lines[endIdx].trim() === '' || /^\/\/\s*[-=]{5,}\s*$/.test(lines[endIdx].trim()))
  ) {
    endIdx--
  }

  return {
    code: lines.slice(startIdx, endIdx + 1).join('\n'),
    startLine: startIdx + 1,
    endLine: endIdx + 1,
  }
}

export function extractAllStdlibImplementations(
  repoRoot: string,
  highlighter: Highlighter,
): Record<string, StdlibImplementation> {
  const out: Record<string, StdlibImplementation> = {}

  for (const spec of STDLIB_SPECS) {
    const absPath = path.join(repoRoot, spec.repoPath)
    if (!fs.existsSync(absPath)) continue

    const { code, startLine, endLine } = extractSlice(absPath, spec)
    const lang: 'oven' | 'rust' = spec.layer === 'oven-l1' ? 'oven' : 'rust'
    const html =
      lang === 'oven'
        ? highlightOvenCode(code)
        : highlighter.codeToHtml(code, {
            lang: 'rust',
            themes: {
              light: 'github-light',
              dark: 'github-dark-default',
            },
            defaultColor: false,
          })

    out[spec.id] = {
      id: spec.id,
      title: spec.title,
      layer: spec.layer,
      layerLabel: spec.layer === 'oven-l1' ? LAYER1_LABEL : LAYER0_LABEL,
      lang,
      repoPath: spec.repoPath,
      startLine,
      endLine,
      code,
      html,
      certifiedL3: spec.certifiedL3,
      moduleNotes: spec.moduleNotes,
    }
  }

  return out
}

/**
 * Map a Master Security Matrix row (`docs/stdlib/README.md`) to its `implId`.
 */
export function resolveMatrixImplId(primitive: string, importPath: string): string | undefined {
  const p = primitive.trim()
  const imp = importPath.trim()

  // Abstract interfaces & planned roadmap primitives have no concrete implementation yet
  if (/\bstd\.assump\b/.test(p) || /\bstd\.assump\b/.test(imp)) return undefined
  if (/\bML-DSA\b|\bSLH-DSA\b/.test(p)) return undefined

  // Layer-1 self-hosted .oven matches first
  if (/\bHMAC_SHA256\b/.test(p)) return 'HMAC_SHA256'
  if (/\bAES_CMAC\b/.test(p)) return 'AES_CMAC'
  if (/\bAES_CFB\b|\bAES_OFB\b|\bAES_CTR\b/.test(p)) return 'AES_Modes'
  if (/\bElGamal\b/.test(p)) return 'ElGamal'
  if (/\bRabin\b/.test(p)) return 'Rabin'
  if (/\bGoldwasserMicali\b/.test(p)) return 'GoldwasserMicali'
  if (/\bPaillier\b/.test(p)) return 'Paillier'
  if (/\bRSA_OAEP\b/.test(p)) return 'RSA_OAEP'
  if (/\bRSA_PSS\b/.test(p)) return 'RSA_PSS'
  if (/\bShamir\b/.test(p)) return 'Shamir'
  if (/\bOT\s*\/\s*PSI\b/.test(p)) return 'PSI'
  if (/\bFrontier Stdlib\b/.test(p)) return 'TraitorTracing'

  // Layer-0 Rust matches (check more specific composite names before inner curve names)
  if (/\bSigmaBullets\b/.test(p)) return 'SigmaBullets'
  if (/\bstd\.math\b/.test(p)) return 'std_math'
  if (/\bstd\.linalg\b|\bstd\.poly\b/.test(p)) return 'std_poly'
  if (/\bstd\.bytes\b/.test(p)) return 'std_bytes'
  if (/\bstd\.io\b/.test(p)) return 'std_io'
  if (/\bstd\.dist\b/.test(p)) return 'std_dist'
  if (/\bSHA256\b/.test(p)) return 'SHA256'
  if (/\bSHA3_256\b/.test(p)) return 'SHA3_256'
  if (/\bBLAKE3\b/.test(p)) return 'BLAKE3'
  if (/\bmerkle_root\b/.test(p)) return 'merkle_root'
  if (/\bRandomOracle\b|\bROM\b/.test(p)) return 'RandomOracle'
  if (/\bPoseidon2\b/.test(p)) return 'Poseidon2'
  if (/\bAES_GCM\b/.test(p)) return 'AES_GCM'
  if (/\bChaCha20_Poly1305\b/.test(p)) return 'ChaCha20_Poly1305'
  if (/\bAES128\b/.test(p)) return 'AES128'
  if (/\bChaCha20\b/.test(p)) return 'ChaCha20'
  if (/\bOTP\b/.test(p)) return 'OTP'
  if (/\bSPECK\b/.test(p)) return 'SPECK'
  if (/\bAscon\b/.test(p)) return 'Ascon'
  if (/\bP256\b/.test(p)) return 'P256'
  if (/\bRistretto255\b/.test(p)) return 'Ristretto255'
  if (/\bBLS12_381\b/.test(p)) return 'BLS12_381'
  if (/\bbatch_ec_mul\b/.test(p)) return 'batch_ec_mul'
  if (/\bgoldreich_levin_bit\b/.test(p)) return 'goldreich_levin_bit'
  if (/\bMLKEM\b/.test(p)) return 'MLKEM'
  if (/\bLWE\s*\/\s*MLWE\b/.test(p)) return 'NTT_trace'
  if (/\bstd\.classical\b/.test(p) || /\bstd\.classical\b/.test(imp)) return 'Caesar'
  if (/\b3DES\b|\bCBC-PKCS7\b/.test(p)) return 'TripleDES'
  if (/\bstd\.legacy\b/.test(p) || /\bstd\.legacy\b/.test(imp)) return 'DES'

  return undefined
}

/**
 * Map a section heading (`## ...` or `### ...`) immediately preceding a
 * Security & Industry Profile Card in `docs/stdlib/*.md` to its `implId`.
 */
export function resolveHeadingImplId(headingText: string, sourceRelPath: string): string | undefined {
  if (!sourceRelPath.startsWith('stdlib/')) return undefined
  const h = headingText.trim()

  // Layer-1 self-hosted .oven sections
  if (/\bHMAC_SHA256\b/.test(h)) return 'HMAC_SHA256'
  if (/\bAES_CMAC\b/.test(h)) return 'AES_CMAC'
  if (/\bAES_CFB\b|\bAES_OFB\b|\bAES_CTR\b/.test(h)) return 'AES_Modes'
  if (/\bShamir\b/.test(h)) return 'Shamir'
  if (/\bElGamal\b/.test(h)) return 'ElGamal'
  if (/\bRabin\b/.test(h)) return 'Rabin'
  if (/\bGoldwasserMicali\b/.test(h)) return 'GoldwasserMicali'
  if (/\bPaillier\b/.test(h)) return 'Paillier'
  if (/\bRSA_OAEP\b.*\bRSA_PSS\b/.test(h)) return 'RSA_OAEP_PSS'
  if (/\bRSA_OAEP\b/.test(h)) return 'RSA_OAEP'
  if (/\bRSA_PSS\b/.test(h)) return 'RSA_PSS'
  if (/\bTraitorTracing\b/.test(h)) return 'TraitorTracing'
  if (/\bBroadcastEnc\b/.test(h)) return 'BroadcastEnc'
  if (/\bVDF\b/.test(h)) return 'VDF'
  if (/\bTLP\b/.test(h)) return 'TLP'
  if (/\bAdaptorSig\b/.test(h)) return 'AdaptorSig'
  if (/\bOblivious Transfer\b|\bOT\s*\/\s*F_OT\b/.test(h)) return 'OT'
  if (/\bPrivate Set Intersection\b|\bPSI\b/.test(h)) return 'PSI'

  // Layer-0 Rust sections
  if (/\bIPFE\b/.test(h)) return 'IPFE'
  if (/\bABE\b/.test(h)) return 'ABE'
  if (/\bPuncturedPRF\b/.test(h)) return 'PuncturedPRF'
  if (/\bFROST\b/.test(h)) return 'FROST'
  if (/\bPathORAM\b/.test(h)) return 'PathORAM'

  if (/\bSHA256\b/.test(h)) return 'SHA256'
  if (/\bSHA3_256\b/.test(h)) return 'SHA3_256'
  if (/\bBLAKE3\b/.test(h)) return 'BLAKE3'
  if (/\bmerkle_root\b/.test(h)) return 'merkle_root'
  if (/\bRandomOracle\b|\bROM\b/.test(h)) return 'RandomOracle'
  if (/\bPoseidon2\b/.test(h)) return 'Poseidon2'

  if (/\bAES_GCM\b/.test(h)) return 'AES_GCM'
  if (/\bChaCha20_Poly1305\b/.test(h)) return 'ChaCha20_Poly1305'
  if (/\bAES128\b/.test(h)) return 'AES128'
  if (/\bChaCha20Rng\b|\bCSPRNG\b/.test(h)) return 'ChaCha20'
  if (/\bChaCha20\b/.test(h)) return 'ChaCha20'
  if (/\bOTP\b/.test(h)) return 'OTP'
  if (/\bSPECK\b/.test(h)) return 'SPECK'
  if (/\bAscon\b/.test(h)) return 'Ascon'

  if (/\bP256\b/.test(h)) return 'P256'
  if (/\bRistretto255\b/.test(h)) return 'Ristretto255'
  if (/\bBLS12_381\b/.test(h)) return 'BLS12_381'
  if (/\bbatch_ec_mul\b/.test(h)) return 'batch_ec_mul'
  if (/\bgoldreich_levin_bit\b/.test(h)) return 'goldreich_levin_bit'

  if (/\bMLKEM\b/.test(h)) return 'MLKEM'
  if (/\bLWE\s*\/\s*MLWE\b/.test(h)) return 'NTT_trace'
  if (/\bSigmaBullets\b|\bPedersen Commitments\b/.test(h)) return 'SigmaBullets'

  if (/\bCaesar\b/.test(h)) return 'Caesar'
  if (/\bVigenere\b/.test(h)) return 'Vigenere'
  if (/\bRailFence\b/.test(h)) return 'RailFence'
  if (/\bDoubleDES\b/.test(h)) return 'DoubleDES'
  if (/\b3DES\b|\bLegacy Deprecated\b/.test(h)) return 'TripleDES'
  if (/\bDES\b/.test(h)) return 'DES'
  if (/\bMD5\b/.test(h)) return 'MD5'
  if (/\bRC4\b|\bECB\b|\bTextbookRSA\b/.test(h)) return 'RC4'
  if (/\bCBC_MAC\b/.test(h)) return 'CBC_MAC'

  if (/\bstd\.math\b/.test(h)) return 'std_math'
  if (/\bGF\(2\^n\)/.test(h)) return 'GF2n'
  if (/\bstd\.linalg\b/.test(h)) return 'std_linalg'
  if (/\bstd\.poly\b/.test(h)) return 'std_poly'
  if (/\bstd\.dist\b/.test(h)) return 'std_dist'
  if (/\bstd\.bytes\b/.test(h)) return 'std_bytes'
  if (/\bstd\.text\b/.test(h)) return 'std_text'
  if (/\bstd\.io\b/.test(h)) return 'std_io'

  return undefined
}
