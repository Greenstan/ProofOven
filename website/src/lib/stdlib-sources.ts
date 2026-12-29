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
    startMatch: /^scheme AES_CTR is SymEnc:/,
    endMatch: /^scheme AES_OFB is SymEnc:/,
  },
  {
    id: 'AES_OFB',
    title: 'AES_OFB',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/aes_modes.oven',
    moduleNotes: 'NIST SP 800-38A Output Feedback Mode over Layer-0 AES128',
    certifiedL3: true,
    startMatch: /^scheme AES_OFB is SymEnc:/,
    endMatch: /^scheme AES_CFB is SymEnc:/,
  },
  {
    id: 'AES_CFB',
    title: 'AES_CFB',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/aes_modes.oven',
    moduleNotes: 'NIST SP 800-38A Cipher Feedback Mode (128-bit) over Layer-0 AES128',
    certifiedL3: true,
    startMatch: /^scheme AES_CFB is SymEnc:/,
    endMatch: /^fn cmac_dbl\(/,
  },
  {
    id: 'AES_CMAC',
    title: 'AES_CMAC',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/aes_modes.oven',
    moduleNotes: 'NIST SP 800-38B / RFC 4493 Cipher-Based MAC over Layer-0 AES128',
    certifiedL3: true,
    startMatch: /^scheme AES_CMAC is MAC:/,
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
    startMatch: /^scheme RSA_OAEP is PKE:/,
    endMatch: /^scheme RSA_PSS is Sig:/,
  },
  {
    id: 'RSA_PSS',
    title: 'RSA_PSS (RFC 8017)',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/rsa_padding.oven',
    moduleNotes: 'RFC 8017 Sections 8.1/9.1 RSASSA-PSS with MGF1-SHA256 and L3 proof',
    certifiedL3: true,
    startMatch: /^scheme RSA_PSS is Sig:/,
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
    id: 'LatticeTLP',
    title: 'LatticeTLP (Post-Quantum Ring-LWE Time-Lock Puzzle)',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/pq_tlp.oven',
    moduleNotes: 'Post-quantum iterated Ring-LWE / CircSmallSecretLWE time-lock puzzle with O(1) trapdoor unlock and L3 QPT theorem',
    certifiedL3: true,
    fullFile: true,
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
  // --- Advanced Frontier Schemes (`frontier_advanced.oven`) ---
  {
    id: 'FROST',
    title: 'FROST (RFC 9591 Threshold Schnorr)',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/frontier_advanced.oven',
    moduleNotes: '2-round commitment-binding threshold Schnorr signatures over Ristretto255 in pure .oven',
    certifiedL3: true,
    startMatch: /^\/\/ 1\. FROST\b/,
    endMatch: /^\/\/ 2\. IPFE\b/,
  },
  {
    id: 'IPFE',
    title: 'IPFE (ABDP15 Inner-Product FE)',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/frontier_advanced.oven',
    moduleNotes: 'DDH Inner-Product Functional Encryption over Ristretto255 with BSGS recovery in pure .oven',
    certifiedL3: true,
    startMatch: /^\/\/ 2\. IPFE\b/,
    endMatch: /^\/\/ 3\. ABE\b/,
  },
  {
    id: 'ABE',
    title: 'ABE (BSW07 Threshold CP-ABE)',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/frontier_advanced.oven',
    moduleNotes: 'Collusion-resistant threshold CP-ABE over BLS12-381 Type-3 pairings in pure .oven',
    certifiedL3: true,
    startMatch: /^\/\/ 3\. ABE\b/,
    endMatch: /^\/\/ 4\. PuncturedPRF\b/,
  },
  {
    id: 'PuncturedPRF',
    title: 'PuncturedPRF (128-Level GGM Tree)',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/frontier_advanced.oven',
    moduleNotes: 'SHA-256 GGM binary-tree copath punctured pseudorandom function in pure .oven',
    certifiedL3: true,
    startMatch: /^\/\/ 4\. PuncturedPRF\b/,
    endMatch: /^\/\/ 5\. iO\b/,
  },
  {
    id: 'iO',
    title: 'iO (Circuit Model & Sahai-Waters PKE)',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/frontier_advanced.oven',
    moduleNotes: 'Executable obfuscation harness and Sahai-Waters punctured-PRF PKE in pure .oven',
    certifiedL3: true,
    startMatch: /^\/\/ 5\. iO\b/,
    endMatch: /^\/\/ 6\. PathORAM\b/,
  },
  {
    id: 'PathORAM',
    title: 'PathORAM (Stefanov et al. 2013)',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/frontier_advanced.oven',
    moduleNotes: 'Binary-tree Path ORAM with stash, leaf remapping, and greedy path eviction plus L3 proof',
    certifiedL3: true,
    startMatch: /^\/\/ 6\. PathORAM\b/,
  },
  // --- ZKP, Merkle & Hard-Core Helpers (`zk_and_helpers.oven`) ---
  {
    id: 'SigmaBullets',
    title: 'SigmaBullets (Ristretto255 Schnorr + IPA)',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/zk_and_helpers.oven',
    moduleNotes: 'Concrete Ristretto255 Pedersen commitments, Schnorr Sigma, and Bulletproofs-style IPA in pure .oven',
    certifiedL3: true,
    startMatch: /^\/\/ 1\. SigmaBullets\b/,
    endMatch: /^\/\/ 2\. Domain-Separated BLAKE3\b/,
  },
  {
    id: 'merkle_root',
    title: 'merkle_root (BLAKE3 Merkle Tree)',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/zk_and_helpers.oven',
    moduleNotes: 'Domain-separated BLAKE3 binary Merkle tree over Layer-0 BLAKE3 in pure .oven',
    certifiedL3: true,
    startMatch: /^\/\/ 2\. Domain-Separated BLAKE3\b/,
    endMatch: /^\/\/ 3\. Goldreich-Levin\b/,
  },
  {
    id: 'goldreich_levin_bit',
    title: 'goldreich_levin_bit (Hard-Core Predicate)',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/zk_and_helpers.oven',
    moduleNotes: 'GF(2) inner-product Goldreich-Levin hard-core bit predicate in pure .oven with L3 proof',
    certifiedL3: true,
    startMatch: /^\/\/ 3\. Goldreich-Levin\b/,
  },
  // --- Classical Ciphers (`classical.oven`) ---
  {
    id: 'Caesar',
    title: 'std.classical.Caesar',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/classical.oven',
    moduleNotes: 'Educational shift cipher over Z_26 in pure .oven (broken: 26-key space)',
    certifiedL3: true,
    startMatch: /^\/\/ 1\. Shift Cipher\b/,
    endMatch: /^\/\/ 2\. Polyalphabetic Shift Cipher\b/,
  },
  {
    id: 'Vigenere',
    title: 'std.classical.Vigenere',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/classical.oven',
    moduleNotes: 'Polyalphabetic shift cipher over Z_26 in pure .oven (broken: Kasiski / IoC)',
    certifiedL3: true,
    startMatch: /^\/\/ 2\. Polyalphabetic Shift Cipher\b/,
    endMatch: /^\/\/ 3\. Affine Cipher\b/,
  },
  {
    id: 'Affine',
    title: 'std.classical.Affine',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/classical.oven',
    moduleNotes: 'Affine cipher (a*x + b mod 26) over Z_26 in pure .oven',
    certifiedL3: true,
    startMatch: /^\/\/ 3\. Affine Cipher\b/,
    endMatch: /^\/\/ 4\. Monoalphabetic Substitution Cipher\b/,
  },
  {
    id: 'Substitution',
    title: 'std.classical.Substitution',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/classical.oven',
    moduleNotes: 'Monoalphabetic permutation cipher over Z_26 in pure .oven',
    certifiedL3: true,
    startMatch: /^\/\/ 4\. Monoalphabetic Substitution Cipher\b/,
    endMatch: /^\/\/ 5\. 2x2 Hill Cipher\b/,
  },
  {
    id: 'Hill',
    title: 'std.classical.Hill',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/classical.oven',
    moduleNotes: '2x2 matrix-multiplication block cipher over Z_26 in pure .oven',
    certifiedL3: true,
    startMatch: /^\/\/ 5\. 2x2 Hill Cipher\b/,
    endMatch: /^\/\/ 6\. One-Time Pad\b/,
  },
  {
    id: 'OTP',
    title: 'std.sym.OTP (One-Time Pad)',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/classical.oven',
    moduleNotes: 'Information-theoretic bytewise XOR Vernam cipher in pure .oven with Shannon secrecy theorem',
    certifiedL3: true,
    startMatch: /^\/\/ 6\. One-Time Pad\b/,
    endMatch: /^\/\/ 7\. Rail Fence Transposition Cipher\b/,
  },
  {
    id: 'RailFence',
    title: 'std.classical.RailFence',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/classical.oven',
    moduleNotes: 'Zig-zag transposition cipher in pure .oven (broken: small keyspace)',
    certifiedL3: true,
    startMatch: /^\/\/ 7\. Rail Fence Transposition Cipher\b/,
  },
  // --- Legacy Modes & Wrappers (`legacy_modes.oven`) ---
  {
    id: 'DoubleDES',
    title: 'std.legacy.DoubleDES',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/legacy_modes.oven',
    moduleNotes: '2-key cascade DES over Layer-0 DES block kernel in pure .oven (vulnerable to MitM, BRK-19)',
    certifiedL3: true,
    startMatch: /^\/\/ 1\. Double-DES Cascade\b/,
    endMatch: /^\/\/ 2\. Triple-DES EDE\b/,
  },
  {
    id: 'TripleDES',
    title: 'std.legacy.TripleDES (3DES-EDE)',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/legacy_modes.oven',
    moduleNotes: 'Deprecated NIST SP 800-67 EDE 3DES over Layer-0 DES block kernel in pure .oven (64-bit block, Sweet32)',
    certifiedL3: true,
    startMatch: /^\/\/ 2\. Triple-DES EDE\b/,
    endMatch: /^\/\/ 3\. AES-128 Electronic Codebook\b/,
  },
  {
    id: 'AES_ECB',
    title: 'std.legacy.AES_ECB',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/legacy_modes.oven',
    moduleNotes: 'Unauthenticated deterministic ECB mode over Layer-0 AES128 in pure .oven (leaks block equality)',
    certifiedL3: true,
    startMatch: /^\/\/ 3\. AES-128 Electronic Codebook\b/,
    endMatch: /^\/\/ 4\. Unauthenticated AES-128 CBC\b/,
  },
  {
    id: 'AES_CBC_NoMAC',
    title: 'std.legacy.AES_CBC_NoMAC',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/legacy_modes.oven',
    moduleNotes: 'PKCS#7 padded AES-CBC without authentication over Layer-0 AES128 in pure .oven (padding oracle risk)',
    certifiedL3: true,
    startMatch: /^\/\/ 4\. Unauthenticated AES-128 CBC\b/,
    endMatch: /^\/\/ 5\. Raw Fixed-Length AES-128 CBC-MAC\b/,
  },
  {
    id: 'CBC_MAC',
    title: 'std.legacy.CBC_MAC',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/legacy_modes.oven',
    moduleNotes: 'Raw un-prefixed AES-128 CBC-MAC over Layer-0 AES128 in pure .oven (variable-length forgery)',
    certifiedL3: true,
    startMatch: /^\/\/ 5\. Raw Fixed-Length AES-128 CBC-MAC\b/,
    endMatch: /^\/\/ 6\. Textbook RSA\b/,
  },
  {
    id: 'TextbookRSA',
    title: 'std.legacy.TextbookRSA',
    layer: 'oven-l1',
    repoPath: 'compiler/crates/proofoven-eval/stdlib/legacy_modes.oven',
    moduleNotes: 'Unpadded deterministic m^e mod n RSA over Layer-0 mod_pow in pure .oven (broken: malleable, Hastad)',
    certifiedL3: true,
    startMatch: /^\/\/ 6\. Textbook RSA\b/,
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

  // --- Elliptic Curves ---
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

  // --- Legacy Byte/Block Kernels (`std.legacy.*`) ---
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
    id: 'std_lattice',
    title: 'std.lattice.Lattice (Integer Lattices, LLL/BKZ & Sampling)',
    layer: 'rust-l0',
    repoPath: 'compiler/crates/proofoven-eval/src/stdlib/lattice.rs',
    moduleNotes: 'Exact BigInt Lattice namespace, q-ary/NTRU/HNP/knapsack/Kannan builders, 17 reduction/geometry/sampling methods, and HNF equality',
    startMatch: /^pub fn lattice_namespace\(/,
    endMatch: /^pub fn lattice_basis_to_matrix\(/,
    maxLines: 110,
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
  if (/\bLatticeTLP\b|\bPQ_TLP\b/.test(p)) return 'LatticeTLP'
  if (/\bOT\s*\/\s*PSI\b/.test(p)) return 'PSI'
  if (/\bFrontier Stdlib\b/.test(p)) return 'TraitorTracing'

  // Layer-0 Rust matches (check more specific composite names before inner curve names)
  if (/\bSigmaBullets\b/.test(p)) return 'SigmaBullets'
  if (/\bstd\.math\b/.test(p)) return 'std_math'
  if (/\bstd\.lattice\b|\bLattice\b/.test(p) || /\bstd\.lattice\b/.test(imp)) return 'std_lattice'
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
  if (/\bLatticeTLP\b|\bPQ_TLP\b/.test(h)) return 'LatticeTLP'
  if (/\bTLP\b/.test(h)) return 'TLP'
  if (/\bAdaptorSig\b/.test(h)) return 'AdaptorSig'
  if (/\bFROST\b/.test(h)) return 'FROST'
  if (/\bIPFE\b/.test(h)) return 'IPFE'
  if (/\bABE\b/.test(h)) return 'ABE'
  if (/\bPuncturedPRF\b/.test(h)) return 'PuncturedPRF'
  if (/\biO\b/.test(h)) return 'iO'
  if (/\bPathORAM\b/.test(h)) return 'PathORAM'
  if (/\bOblivious Transfer\b|\bOT\s*\/\s*F_OT\b/.test(h)) return 'OT'
  if (/\bPrivate Set Intersection\b|\bPSI\b/.test(h)) return 'PSI'
  if (/\bSigmaBullets\b|\bPedersen Commitments\b/.test(h)) return 'SigmaBullets'
  if (/\bmerkle_root\b/.test(h)) return 'merkle_root'
  if (/\bgoldreich_levin_bit\b/.test(h)) return 'goldreich_levin_bit'
  if (/\bOTP\b/.test(h)) return 'OTP'
  if (/\bCaesar\b/.test(h)) return 'Caesar'
  if (/\bVigenere\b/.test(h)) return 'Vigenere'
  if (/\bAffine\b/.test(h)) return 'Affine'
  if (/\bSubstitution\b/.test(h)) return 'Substitution'
  if (/\bHill\b/.test(h)) return 'Hill'
  if (/\bRailFence\b/.test(h)) return 'RailFence'
  if (/\bDoubleDES\b/.test(h)) return 'DoubleDES'
  if (/\b3DES\b|\bLegacy Deprecated\b/.test(h)) return 'TripleDES'
  if (/\bCBC_MAC\b/.test(h)) return 'CBC_MAC'

  // Layer-0 Rust sections
  if (/\bSHA256\b/.test(h)) return 'SHA256'
  if (/\bSHA3_256\b/.test(h)) return 'SHA3_256'
  if (/\bBLAKE3\b/.test(h)) return 'BLAKE3'
  if (/\bRandomOracle\b|\bROM\b/.test(h)) return 'RandomOracle'
  if (/\bPoseidon2\b/.test(h)) return 'Poseidon2'

  if (/\bAES_GCM\b/.test(h)) return 'AES_GCM'
  if (/\bChaCha20_Poly1305\b/.test(h)) return 'ChaCha20_Poly1305'
  if (/\bAES128\b/.test(h)) return 'AES128'
  if (/\bChaCha20Rng\b|\bCSPRNG\b/.test(h)) return 'ChaCha20'
  if (/\bChaCha20\b/.test(h)) return 'ChaCha20'
  if (/\bSPECK\b/.test(h)) return 'SPECK'
  if (/\bAscon\b/.test(h)) return 'Ascon'

  if (/\bP256\b/.test(h)) return 'P256'
  if (/\bRistretto255\b/.test(h)) return 'Ristretto255'
  if (/\bBLS12_381\b/.test(h)) return 'BLS12_381'
  if (/\bbatch_ec_mul\b/.test(h)) return 'batch_ec_mul'

  if (/\bMLKEM\b/.test(h)) return 'MLKEM'
  if (/\bLWE\s*\/\s*MLWE\b/.test(h)) return 'NTT_trace'

  if (/\bDES\b/.test(h)) return 'DES'
  if (/\bMD5\b/.test(h)) return 'MD5'
  if (/\bRC4\b|\bECB\b|\bTextbookRSA\b/.test(h)) return 'RC4'

  if (/\bstd\.math\b/.test(h)) return 'std_math'
  if (sourceRelPath === 'stdlib/lattices.md' || /\bstd\.lattice\b|\bLattice\b/.test(h)) {
    return 'std_lattice'
  }
  if (/\bGF\(2\^n\)/.test(h)) return 'GF2n'
  if (/\bstd\.linalg\b/.test(h)) return 'std_linalg'
  if (/\bstd\.poly\b/.test(h)) return 'std_poly'
  if (/\bstd\.dist\b/.test(h)) return 'std_dist'
  if (/\bstd\.bytes\b/.test(h)) return 'std_bytes'
  if (/\bstd\.text\b/.test(h)) return 'std_text'
  if (/\bstd\.io\b/.test(h)) return 'std_io'

  return undefined
}
