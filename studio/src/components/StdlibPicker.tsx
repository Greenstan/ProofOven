import { useMemo, useState } from "react";

export type StdlibCategory =
  | "All"
  | "AEAD & Sym"
  | "Hash & Trace"
  | "PK & Pairings"
  | "PQC"
  | "ZKP & MPC"
  | "Math"
  | "Classical & Legacy";

export type SecurityStatus = "SECURE" | "PQC" | "LEGACY" | "BROKEN" | "TOY";

export interface StdlibPrimitive {
  name: string;
  modulePath: string;
  category: Exclude<StdlibCategory, "All">;
  status: SecurityStatus;
  classicalBits: string;
  quantumBits: string;
  description: string;
  snippet: string;
}

export interface StdlibPickerProps {
  source: string;
  onInsertPrimitive: (primitive: StdlibPrimitive, mode: "full" | "import_only") => void;
}

const CATEGORIES: StdlibCategory[] = [
  "All",
  "AEAD & Sym",
  "Hash & Trace",
  "PK & Pairings",
  "PQC",
  "ZKP & MPC",
  "Math",
  "Classical & Legacy",
];

export const STDLIB_CATALOG: StdlibPrimitive[] = [
  // AEAD & Sym
  {
    name: "AES_GCM",
    modulePath: "std.crypto.AES_GCM",
    category: "AEAD & Sym",
    status: "SECURE",
    classicalBits: "128b",
    quantumBits: "64b",
    description: "NIST SP 800-38D AES-128-GCM authenticated encryption with associated data.",
    snippet: `// AES-128-GCM AEAD encryption + tag verification
k_gcm = hex"000102030405060708090a0b0c0d0e0f"
iv_gcm = hex"cafebabefacedbaddecaf888"
(ct_gcm, tag_gcm) = AES_GCM.encrypt(k_gcm, iv_gcm, "header", "secret payload")
pt_gcm = AES_GCM.decrypt(k_gcm, iv_gcm, "header", ct_gcm, tag_gcm)`,
  },
  {
    name: "ChaCha20_Poly1305",
    modulePath: "std.crypto.ChaCha20_Poly1305",
    category: "AEAD & Sym",
    status: "SECURE",
    classicalBits: "256b",
    quantumBits: "128b",
    description: "RFC 8439 ChaCha20-Poly1305 AEAD cipher (constant-time ARX + universal MAC).",
    snippet: `// RFC 8439 ChaCha20-Poly1305 AEAD
k_cc = hex"808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f"
n_cc = hex"070000004041424344454647"
(ct_cc, tag_cc) = ChaCha20_Poly1305.encrypt(k_cc, n_cc, "aad", "authenticated msg")
pt_cc = ChaCha20_Poly1305.decrypt(k_cc, n_cc, "aad", ct_cc, tag_cc)`,
  },
  {
    name: "AES128",
    modulePath: "std.crypto.AES128",
    category: "AEAD & Sym",
    status: "SECURE",
    classicalBits: "128b",
    quantumBits: "64b",
    description: "FIPS 197 AES-128 block cipher primitive (128-bit block, 10 rounds).",
    snippet: `// FIPS 197 AES-128 single-block encrypt/decrypt
aes_k = hex"2b7e151628aed2a6abf7158809cf4f3c"
aes_p = hex"3243f6a8885a308d313198a2e0370734"
aes_c = AES128.encrypt(key = aes_k, pt = aes_p)`,
  },
  {
    name: "ChaCha20",
    modulePath: "std.crypto.ChaCha20",
    category: "AEAD & Sym",
    status: "SECURE",
    classicalBits: "256b",
    quantumBits: "128b",
    description: "RFC 8439 ChaCha20 stream cipher (pair with Poly1305/HMAC for integrity).",
    snippet: `// RFC 8439 ChaCha20 stream encryption
cc_k = hex"000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"
cc_n = hex"000000000000004a00000000"
cc_ct = ChaCha20.encrypt(cc_k, cc_n, 1, "stream message")`,
  },
  {
    name: "AES_CMAC",
    modulePath: "std.crypto.AES_CMAC",
    category: "AEAD & Sym",
    status: "SECURE",
    classicalBits: "128b",
    quantumBits: "64b",
    description: "RFC 4493 AES-128-CMAC message authentication code (safe for variable lengths).",
    snippet: `// RFC 4493 AES-CMAC tag computation
cmac_k = hex"2b7e151628aed2a6abf7158809cf4f3c"
cmac_tag = AES_CMAC.mac(key = cmac_k, msg = "authenticated message")`,
  },
  {
    name: "AES_CFB",
    modulePath: "std.crypto.AES_CFB",
    category: "AEAD & Sym",
    status: "LEGACY",
    classicalBits: "128b*",
    quantumBits: "64b*",
    description: "NIST SP 800-38A AES-CFB unauthenticated mode (requires separate MAC).",
    snippet: `// AES-CFB mode (unauthenticated -- pair with HMAC_SHA256 or AES_CMAC)
cfb_k = hex"2b7e151628aed2a6abf7158809cf4f3c"
cfb_iv = hex"000102030405060708090a0b0c0d0e0f"
cfb_ct = AES_CFB.encrypt(key = cfb_k, iv = cfb_iv, data = "cfb plaintext")`,
  },
  {
    name: "AES_OFB",
    modulePath: "std.crypto.AES_OFB",
    category: "AEAD & Sym",
    status: "LEGACY",
    classicalBits: "128b*",
    quantumBits: "64b*",
    description: "NIST SP 800-38A AES-OFB synchronous stream mode (malleable without MAC).",
    snippet: `// AES-OFB mode (unauthenticated -- pair with MAC)
ofb_k = hex"2b7e151628aed2a6abf7158809cf4f3c"
ofb_iv = hex"000102030405060708090a0b0c0d0e0f"
ofb_ct = AES_OFB.encrypt(key = ofb_k, iv = ofb_iv, data = "ofb plaintext")`,
  },
  {
    name: "AES_CTR",
    modulePath: "std.crypto.AES_CTR",
    category: "AEAD & Sym",
    status: "LEGACY",
    classicalBits: "128b*",
    quantumBits: "64b*",
    description: "NIST SP 800-38A AES-CTR mode (IND-CPA only; malleable without a MAC).",
    snippet: `// AES-CTR mode (unauthenticated -- pair with HMAC_SHA256 or use AES_GCM)
ctr_k = hex"2b7e151628aed2a6abf7158809cf4f3c"
ctr_iv = hex"f0f1f2f3f4f5f6f7f8f9fafbfcfdfeff"
ctr_ct = AES_CTR.encrypt(key = ctr_k, iv = ctr_iv, data = "counter mode payload")`,
  },

  // Hash & Trace
  {
    name: "SHA256",
    modulePath: "std.hash.SHA256",
    category: "Hash & Trace",
    status: "SECURE",
    classicalBits: "128b",
    quantumBits: "85b",
    description: "FIPS 180-4 SHA-256 cryptographic hash function (256-bit digest).",
    snippet: `// FIPS 180-4 SHA-256 digest
digest = SHA256("ProofOven transcript")
print("SHA-256:", digest)`,
  },
  {
    name: "SHA3_256",
    modulePath: "std.hash.SHA3_256",
    category: "Hash & Trace",
    status: "SECURE",
    classicalBits: "128b",
    quantumBits: "85b",
    description: "NIST FIPS 202 Keccak sponge SHA3-256 (immune to length-extension).",
    snippet: `// FIPS 202 SHA3-256 digest
h3 = SHA3_256("abc")
print("SHA3-256:", h3)`,
  },
  {
    name: "BLAKE3",
    modulePath: "std.hash.BLAKE3",
    category: "Hash & Trace",
    status: "SECURE",
    classicalBits: "128b",
    quantumBits: "85b",
    description: "High-speed Merkle-tree cryptographic hash function (256-bit default).",
    snippet: `// BLAKE3 hash digest
b3 = BLAKE3("ProofOven")
print("BLAKE3:", b3)`,
  },
  {
    name: "HMAC_SHA256",
    modulePath: "std.hash.HMAC_SHA256",
    category: "Hash & Trace",
    status: "SECURE",
    classicalBits: "256b",
    quantumBits: "128b",
    description: "RFC 2104 / 4231 keyed-hash MAC built on SHA-256 (PRF / EUF-CMA).",
    snippet: `// RFC 4231 HMAC-SHA256 authentication tag
tag = HMAC_SHA256("shared-secret-key", "message body")
print("HMAC-SHA256:", tag)`,
  },
  {
    name: "Poseidon2",
    modulePath: "std.hash.Poseidon2",
    category: "Hash & Trace",
    status: "SECURE",
    classicalBits: "128b",
    quantumBits: "85b",
    description: "ZK-friendly arithmetic sponge hash over the Goldilocks prime field.",
    snippet: `// Poseidon2 algebraic hash (Goldilocks field)
p2_out = Poseidon2(42, 1337)
print("Poseidon2:", p2_out)`,
  },
  {
    name: "SHA256_trace",
    modulePath: "std.crypto.SHA256_trace",
    category: "Hash & Trace",
    status: "SECURE",
    classicalBits: "128b",
    quantumBits: "85b",
    description: "Emits full 64-round compression state trace for SHA-256 inspection.",
    snippet: `// Inspect SHA-256 64-round compression trace
sha_tr = SHA256_trace("abc")
print("SHA-256 traced rounds:", len(sha_tr))`,
  },
  {
    name: "AES128_trace",
    modulePath: "std.crypto.AES128_trace",
    category: "Hash & Trace",
    status: "SECURE",
    classicalBits: "128b",
    quantumBits: "64b",
    description: "Emits round-by-round SubBytes/ShiftRows/MixColumns state trace for AES-128.",
    snippet: `// Inspect FIPS 197 AES-128 round states
aes_tr = AES128_trace(
  key = hex"2b7e151628aed2a6abf7158809cf4f3c",
  pt = hex"3243f6a8885a308d313198a2e0370734"
)
print("AES-128 trace steps:", len(aes_tr))`,
  },
  {
    name: "ChaCha20_trace",
    modulePath: "std.crypto.ChaCha20_trace",
    category: "Hash & Trace",
    status: "SECURE",
    classicalBits: "256b",
    quantumBits: "128b",
    description: "Emits 20-round quarter-round matrix trace for ChaCha20 block function.",
    snippet: `// Inspect ChaCha20 20-round state matrix trace
cc_tr = ChaCha20_trace(
  hex"000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f",
  hex"000000000000004a00000000",
  1
)
print("ChaCha20 trace steps:", len(cc_tr))`,
  },

  // PK & Pairings
  {
    name: "P256",
    modulePath: "std.ec.P256",
    category: "PK & Pairings",
    status: "SECURE",
    classicalBits: "128b",
    quantumBits: "0b (Shor)",
    description: "NIST P-256 (secp256r1) prime-order elliptic curve group for ECDH/ECDSA.",
    snippet: `// NIST P-256 scalar multiplication & ECDH
sk_a = 1234567
pk_a = P256.G * sk_a
print("P-256 public key:", pk_a)`,
  },
  {
    name: "Ristretto255",
    modulePath: "std.ec.Ristretto255",
    category: "PK & Pairings",
    status: "SECURE",
    classicalBits: "126b",
    quantumBits: "0b (Shor)",
    description: "Prime-order cofactor-free group over Curve25519 (ideal for Schnorr/ZKP).",
    snippet: `// Ristretto255 prime-order group operation
sk = 424242
pk = Ristretto255.G * sk
print("Ristretto255 pk:", pk)`,
  },
  {
    name: "BLS12_381",
    modulePath: "std.ec.BLS12_381",
    category: "PK & Pairings",
    status: "SECURE",
    classicalBits: "128b",
    quantumBits: "0b (Shor)",
    description: "Type-3 pairing-friendly curve (G1, G2, GT) with bilinear pairing check.",
    snippet: `// BLS12-381 Type-3 bilinear pairing check: e(a*G1, b*G2) == e(G1, G2)^(a*b)
p1 = BLS12_381.G1 * 7
p2 = BLS12_381.G2 * 11
gt = BLS12_381.pairing(p1, p2)
print("BLS12-381 GT:", gt)`,
  },
  {
    name: "ElGamal",
    modulePath: "std.crypto.ElGamal",
    category: "PK & Pairings",
    status: "SECURE",
    classicalBits: "128b",
    quantumBits: "0b (Shor)",
    description: "Multiplicative/exponential ElGamal encryption (IND-CPA under DDH).",
    snippet: `// ElGamal keygen & encryption
(eg_pk, eg_sk) = ElGamal.keygen()
eg_ct = ElGamal.encrypt(eg_pk, 42)
eg_pt = ElGamal.decrypt(eg_sk, eg_ct)`,
  },
  {
    name: "Rabin",
    modulePath: "std.crypto.Rabin",
    category: "PK & Pairings",
    status: "LEGACY",
    classicalBits: "112b",
    quantumBits: "0b (Shor)",
    description: "Rabin quadratic-residue cryptosystem (provably as hard as factoring).",
    snippet: `// Rabin trapdoor eval & 4-root inversion
(rab_n, rab_pq) = Rabin.keygen(64)
rab_y = Rabin.eval(rab_n, 12345)
rab_roots = Rabin.invert(rab_pq, rab_y)`,
  },
  {
    name: "GoldwasserMicali",
    modulePath: "std.crypto.GoldwasserMicali",
    category: "PK & Pairings",
    status: "LEGACY",
    classicalBits: "112b",
    quantumBits: "0b (Shor)",
    description: "Bit-wise probabilistic encryption (IND-CPA under Quadratic Residuosity).",
    snippet: `// Goldwasser-Micali XOR-homomorphic bit encryption
(gm_pk, gm_sk) = GoldwasserMicali.keygen(64)
gm_ct = GoldwasserMicali.encrypt(gm_pk, 1)
gm_bit = GoldwasserMicali.decrypt(gm_sk, gm_ct)`,
  },
  {
    name: "Paillier",
    modulePath: "std.crypto.Paillier",
    category: "PK & Pairings",
    status: "SECURE",
    classicalBits: "112b",
    quantumBits: "0b (Shor)",
    description: "Additively homomorphic public-key encryption (IND-CPA under DCR).",
    snippet: `// Paillier additively homomorphic encryption
(pai_pk, pai_sk) = Paillier.keygen(64)
c1 = Paillier.encrypt(pai_pk, 15)
print("Paillier decrypted:", Paillier.decrypt(pai_sk, c1))`,
  },
  {
    name: "goldreich_levin_bit",
    modulePath: "std.crypto.goldreich_levin_bit",
    category: "PK & Pairings",
    status: "SECURE",
    classicalBits: "IT",
    quantumBits: "IT",
    description: "Goldreich-Levin hardcore predicate <x, r> mod 2 for any one-way function.",
    snippet: `// Goldreich-Levin hardcore bit <x, r> mod 2
gl_bit = goldreich_levin_bit(0xdeadbeef, 0x1337c0de)
print("GL hardcore bit:", gl_bit)`,
  },

  // PQC
  {
    name: "MLKEM",
    modulePath: "std.crypto.MLKEM",
    category: "PQC",
    status: "PQC",
    classicalBits: "192b",
    quantumBits: "174b",
    description: "NIST FIPS 203 Module-Lattice KEM (ML-KEM-512 / 768 / 1024).",
    snippet: `// NIST FIPS 203 ML-KEM-768 post-quantum key encapsulation
(ek, dk) = MLKEM.keygen(768)
(ct_kem, ss_enc) = MLKEM.encaps(ek)
ss_dec = MLKEM.decaps(dk, ct_kem)
assert(ss_enc == ss_dec, "ML-KEM-768 shared secret mismatch")`,
  },
  {
    name: "ntt",
    modulePath: "std.poly.ntt",
    category: "PQC",
    status: "PQC",
    classicalBits: "Ring",
    quantumBits: "Ring",
    description: "Forward Number Theoretic Transform over Z_q[X]/(X^n + 1) for lattice crypto.",
    snippet: `// Forward NTT over Kyber prime q = 3329
poly_hat = ntt([1, 2, 3, 4], 3329)
print("NTT coeffs:", poly_hat)`,
  },
  {
    name: "intt",
    modulePath: "std.poly.intt",
    category: "PQC",
    status: "PQC",
    classicalBits: "Ring",
    quantumBits: "Ring",
    description: "Inverse Number Theoretic Transform recovering polynomial coefficients.",
    snippet: `// Inverse NTT round-trip
poly_rec = intt(ntt([1, 2, 3, 4], 3329), 3329)
print("INTT coeffs:", poly_rec)`,
  },
  {
    name: "NTT_trace",
    modulePath: "std.poly.NTT_trace",
    category: "PQC",
    status: "PQC",
    classicalBits: "Ring",
    quantumBits: "Ring",
    description: "Emits butterfly-layer trace for NTT lattice polynomial multiplication.",
    snippet: `// Inspect NTT butterfly layers
ntt_tr = NTT_trace([1, 2, 3, 4])
print("NTT butterfly layers:", len(ntt_tr))`,
  },

  // ZKP & MPC
  {
    name: "SigmaBullets",
    modulePath: "std.zk.SigmaBullets",
    category: "ZKP & MPC",
    status: "SECURE",
    classicalBits: "126b",
    quantumBits: "0b (Shor)",
    description: "Ristretto255 Sigma-protocol & Bulletproofs IPA zero-knowledge prover/verifier.",
    snippet: `// SigmaBullets zero-knowledge proof over Ristretto255
proof = SigmaBullets.prove("domain/stmt", 1337)
ok = SigmaBullets.verify("domain/stmt", proof)
assert(ok, "SigmaBullets proof verification failed")`,
  },
  {
    name: "Shamir",
    modulePath: "std.crypto.Shamir",
    category: "ZKP & MPC",
    status: "SECURE",
    classicalBits: "Perfect IT",
    quantumBits: "Perfect IT",
    description: "Information-theoretically secure (t, n)-threshold Shamir Secret Sharing.",
    snippet: `// (2, 3)-threshold Shamir Secret Sharing over prime field
shares = Shamir.split(1337, 2, 3, 65537)
rec = Shamir.reconstruct([shares[0], shares[2]], 65537)
assert(rec == 1337, "Shamir reconstruction mismatch")`,
  },
  {
    name: "OT (Template)",
    modulePath: "std.crypto.ElGamal",
    category: "ZKP & MPC",
    status: "SECURE",
    classicalBits: "128b",
    quantumBits: "0b (DDH)",
    description: "1-of-2 Oblivious Transfer ideal functionality template for Garbled Circuits & MPC.",
    snippet: `// 1-of-2 Oblivious Transfer functionality stub
functionality F_OT:
  parties: Sender, Receiver
  on input(Sender, Msgs(m0, m1)):
    state_m0 = m0
    state_m1 = m1
  on input(Receiver, Choice(b)):
    chosen = if b == 0 then state_m0 else state_m1
    deliver(Receiver, Output(chosen))`,
  },

  // Math
  {
    name: "crt",
    modulePath: "std.math.crt",
    category: "Math",
    status: "SECURE",
    classicalBits: "Math",
    quantumBits: "Math",
    description: "Chinese Remainder Theorem solver for pairwise coprime moduli.",
    snippet: `// Chinese Remainder Theorem: x = 2 (mod 3), 3 (mod 5), 2 (mod 7)
x_crt = crt([2, 3, 2], [3, 5, 7])
print("CRT solution:", x_crt)`,
  },
  {
    name: "egcd",
    modulePath: "std.math.egcd",
    category: "Math",
    status: "SECURE",
    classicalBits: "Math",
    quantumBits: "Math",
    description: "Extended Euclidean Algorithm returning (g, x, y) with ax + by = g.",
    snippet: `// Extended Euclidean Algorithm
g_xy = egcd(240, 46)
print("egcd(240, 46):", g_xy)`,
  },
  {
    name: "mod_inv",
    modulePath: "std.math.mod_inv",
    category: "Math",
    status: "SECURE",
    classicalBits: "Math",
    quantumBits: "Math",
    description: "Modular multiplicative inverse a^(-1) mod m.",
    snippet: `// Modular inverse: 3^(-1) mod 11 == 4
inv_val = mod_inv(3, 11)
assert(inv_val == 4, "mod_inv check failed")`,
  },
  {
    name: "totient",
    modulePath: "std.math.totient",
    category: "Math",
    status: "SECURE",
    classicalBits: "Math",
    quantumBits: "Math",
    description: "Euler's totient function phi(n) for multiplicative group order.",
    snippet: `// Euler's totient function phi(n)
phi_val = totient(35)
print("phi(35):", phi_val)`,
  },
  {
    name: "is_primitive_root",
    modulePath: "std.math.is_primitive_root",
    category: "Math",
    status: "SECURE",
    classicalBits: "Math",
    quantumBits: "Math",
    description: "Checks whether g generates the multiplicative group Z_p*.",
    snippet: `// Check if 2 is a primitive root mod 11
is_gen = is_primitive_root(2, 11)
print("2 generates Z_11*:", is_gen)`,
  },
  {
    name: "find_generator",
    modulePath: "std.math.find_generator",
    category: "Math",
    status: "SECURE",
    classicalBits: "Math",
    quantumBits: "Math",
    description: "Finds the smallest primitive root generator g of Z_p*.",
    snippet: `// Find smallest generator of Z_23*
gen = find_generator(23)
print("Generator of Z_23*:", gen)`,
  },

  // Classical & Legacy
  {
    name: "Caesar",
    modulePath: "std.classical.Caesar",
    category: "Classical & Legacy",
    status: "TOY",
    classicalBits: "4.7b",
    quantumBits: "2.3b",
    description: "Monoalphabetic shift cipher (26 keys — trivial brute-force).",
    snippet: `// Classical Caesar shift cipher (TOY -- educational only)
ct_caesar = Caesar.encrypt("ATTACKATDAWN", 3)
print("Caesar:", ct_caesar)`,
  },
  {
    name: "Vigenere",
    modulePath: "std.classical.Vigenere",
    category: "Classical & Legacy",
    status: "TOY",
    classicalBits: "<20b",
    quantumBits: "<10b",
    description: "Polyalphabetic substitution cipher (broken by Kasiski/Friedman).",
    snippet: `// Classical Vigenere cipher (TOY -- educational only)
ct_vig = Vigenere.encrypt("ATTACKATDAWN", "LEMON")
print("Vigenere:", ct_vig)`,
  },
  {
    name: "RailFence",
    modulePath: "std.classical.RailFence",
    category: "Classical & Legacy",
    status: "TOY",
    classicalBits: "<10b",
    quantumBits: "<5b",
    description: "Zig-zag transposition cipher (preserves letter frequencies).",
    snippet: `// Classical Rail Fence transposition cipher (TOY)
ct_rf = RailFence.encrypt("WEAREDISCOVEREDFLEEATONCE", 3)
print("RailFence:", ct_rf)`,
  },
  {
    name: "DES",
    modulePath: "std.legacy.DES",
    category: "Classical & Legacy",
    status: "BROKEN",
    classicalBits: "56b",
    quantumBits: "28b",
    description: "Legacy 56-bit Feistel cipher (exhaustively broken; 64-bit block).",
    snippet: `// Legacy DES (BROKEN: 56-bit key -- use AES_GCM instead)
des_ct = DES.encrypt(hex"133457799bbcdff1", hex"0123456789abcdef")`,
  },
  {
    name: "DoubleDES",
    modulePath: "std.legacy.DoubleDES",
    category: "Classical & Legacy",
    status: "BROKEN",
    classicalBits: "57b",
    quantumBits: "28.5b",
    description: "2-key DES cascade (broken by Meet-in-the-Middle in ~2^57 ops).",
    snippet: `// Double-DES (BROKEN via Meet-in-the-Middle attack)
ddes_ct = DoubleDES.encrypt(hex"133457799bbcdff1", hex"0e329232ea6d0d73", hex"0123456789abcdef")`,
  },
  {
    name: "TripleDES",
    modulePath: "std.legacy.TripleDES",
    category: "Classical & Legacy",
    status: "LEGACY",
    classicalBits: "112b",
    quantumBits: "56b",
    description: "3DES EDE mode (Sweet32 64-bit block birthday risk; deprecated).",
    snippet: `// Triple-DES EDE (LEGACY: 64-bit block Sweet32 risk)
tdes_ct = TripleDES.encrypt(hex"0123456789abcdef", hex"0123456789abcdef23456789abcdef01456789abcdef0123")`,
  },
  {
    name: "RC4",
    modulePath: "std.legacy.RC4",
    category: "Classical & Legacy",
    status: "BROKEN",
    classicalBits: "<40b",
    quantumBits: "<20b",
    description: "Legacy stream cipher with severe keystream biases (RFC 7465 banned).",
    snippet: `// Legacy RC4 stream cipher (BROKEN: keystream biases)
rc4_ct = RC4.encrypt("Key", "Plaintext")`,
  },
  {
    name: "MD5",
    modulePath: "std.legacy.MD5",
    category: "Classical & Legacy",
    status: "BROKEN",
    classicalBits: "18b",
    quantumBits: "18b",
    description: "128-bit hash with practical chosen-prefix collisions (use SHA256).",
    snippet: `// Legacy MD5 (BROKEN: practical collisions -- use SHA256/BLAKE3)
md5_h = MD5("abc")`,
  },
  {
    name: "SHA1",
    modulePath: "std.legacy.SHA1",
    category: "Classical & Legacy",
    status: "BROKEN",
    classicalBits: "61b",
    quantumBits: "61b",
    description: "160-bit hash broken by SHAttered / chosen-prefix collisions.",
    snippet: `// Legacy SHA-1 (BROKEN: SHAttered collision -- use SHA256)
sha1_h = SHA1("abc")`,
  },
  {
    name: "CBC_MAC",
    modulePath: "std.legacy.CBC_MAC",
    category: "Classical & Legacy",
    status: "LEGACY",
    classicalBits: "0b (var-len)",
    quantumBits: "0b",
    description: "Raw CBC-MAC (insecure on variable-length messages; use AES_CMAC).",
    snippet: `// Raw CBC-MAC (LEGACY: variable-length forgery -- prefer AES_CMAC)
cbc_tag = CBC_MAC.mac(hex"2b7e151628aed2a6abf7158809cf4f3c", "fixed-16byte-msg")`,
  },
  {
    name: "TextbookRSA",
    modulePath: "std.legacy.TextbookRSA",
    category: "Classical & Legacy",
    status: "BROKEN",
    classicalBits: "0b (IND-CPA)",
    quantumBits: "0b (Shor)",
    description: "Unpadded deterministic RSA (malleable, fails IND-CPA/IND-CCA).",
    snippet: `// Textbook RSA (BROKEN: deterministic & malleable -- demo only)
rsa_c = TextbookRSA.encrypt(42, 65537, 3233)
rsa_m = TextbookRSA.decrypt(rsa_c, 2753, 3233)`,
  },
];

export function isAlreadyImported(source: string, primitive: StdlibPrimitive): boolean {
  const escapedModule = primitive.modulePath.replace(/\./g, "\\.");
  if (new RegExp(`^\\s*import\\b.*\\b${escapedModule}\\b`, "m").test(source)) {
    return true;
  }
  const parts = primitive.modulePath.split(".");
  const base = parts.slice(0, -1).join("\\.");
  const sym = parts[parts.length - 1];
  if (new RegExp(`^\\s*import\\b.*\\b${base}\\.\\{[^}]*\\b${sym}\\b[^}]*\\}`, "m").test(source)) {
    return true;
  }
  return false;
}

export function insertPrimitiveIntoSource(
  source: string,
  primitive: StdlibPrimitive,
  mode: "full" | "import_only",
  cursorPos?: number
): { nextSource: string; alreadyImported: boolean; cursorAfterInsert: number | null } {
  const importLine = `import ${primitive.modulePath}`;
  const alreadyImported = isAlreadyImported(source, primitive);

  let nextSource = source;
  let importDelta = 0;

  if (!alreadyImported) {
    const lines = source.split("\n");
    let insertAfterIdx = -1;
    let lastImportIdx = -1;
    let levelIdx = -1;
    let leadingCommentEnd = -1;

    for (let i = 0; i < lines.length; i++) {
      const t = lines[i].trim();
      if (i === leadingCommentEnd + 1 && (t.startsWith("//") || t === "")) {
        leadingCommentEnd = i;
      }
      if (/^level\s+L[0-3]\b/.test(t) && levelIdx === -1) {
        levelIdx = i;
      }
      if (/^import\s+/.test(t)) {
        lastImportIdx = i;
      }
    }

    if (lastImportIdx >= 0) insertAfterIdx = lastImportIdx;
    else if (levelIdx >= 0) insertAfterIdx = levelIdx;
    else if (leadingCommentEnd >= 0) insertAfterIdx = leadingCommentEnd;

    lines.splice(insertAfterIdx + 1, 0, importLine);
    nextSource = lines.join("\n");
    importDelta = importLine.length + 1;
  }

  let cursorAfterInsert: number | null = null;
  if (mode === "full") {
    const rawPos =
      typeof cursorPos === "number" ? cursorPos + importDelta : nextSource.length;
    const insertPos = Math.max(0, Math.min(nextSource.length, rawPos));
    const before = nextSource.slice(0, insertPos);
    const after = nextSource.slice(insertPos);
    const prefix =
      before.length === 0
        ? ""
        : before.endsWith("\n\n")
          ? ""
          : before.endsWith("\n")
            ? "\n"
            : "\n\n";
    const suffix = after.startsWith("\n") || after.length === 0 ? "\n" : "\n\n";
    const block = `${prefix}${primitive.snippet}${suffix}`;
    nextSource = `${before}${block}${after}`;
    cursorAfterInsert = before.length + block.length;
  }

  return { nextSource, alreadyImported, cursorAfterInsert };
}

export default function StdlibPicker({ source, onInsertPrimitive }: StdlibPickerProps) {
  const [query, setQuery] = useState<string>("");
  const [category, setCategory] = useState<StdlibCategory>("All");

  const filtered = useMemo(() => {
    const q = query.trim().toLowerCase();
    return STDLIB_CATALOG.filter((item) => {
      if (category !== "All" && item.category !== category) return false;
      if (!q) return true;
      return (
        item.name.toLowerCase().includes(q) ||
        item.modulePath.toLowerCase().includes(q) ||
        item.description.toLowerCase().includes(q) ||
        item.status.toLowerCase().includes(q)
      );
    });
  }, [query, category]);

  return (
    <div className="stdlib-picker">
      <div className="stdlib-search-wrap">
        <input
          type="text"
          className="stdlib-search-input"
          placeholder="Search stdlib (AES_GCM, MLKEM, BLS12...)"
          value={query}
          onChange={(e) => setQuery(e.target.value)}
          aria-label="Search stdlib primitives"
        />
        {query && (
          <button
            type="button"
            className="stdlib-search-clear"
            onClick={() => setQuery("")}
            aria-label="Clear search"
          >
            ×
          </button>
        )}
      </div>

      <div className="stdlib-chips" role="tablist" aria-label="Stdlib categories">
        {CATEGORIES.map((cat) => (
          <button
            key={cat}
            type="button"
            className={`stdlib-chip ${category === cat ? "active" : ""}`}
            onClick={() => setCategory(cat)}
          >
            {cat}
          </button>
        ))}
      </div>

      <div className="stdlib-count-row">
        <span>{filtered.length} primitives</span>
        <span>Click + Insert to add code</span>
      </div>

      <div className="stdlib-list">
        {filtered.length === 0 ? (
          <div className="stdlib-empty">No primitives match "{query}".</div>
        ) : (
          filtered.map((item) => {
            const imported = isAlreadyImported(source, item);
            return (
              <div key={item.name} className="stdlib-card">
                <div className="stdlib-card-head">
                  <div className="stdlib-name-group">
                    <span className="stdlib-name">{item.name}</span>
                    {imported && <span className="stdlib-imported-dot" title="Already imported">●</span>}
                  </div>
                  <span className={`sec-pill ${item.status.toLowerCase()}`}>
                    {item.status}
                  </span>
                </div>

                <div className="stdlib-meta">
                  <span>C: {item.classicalBits}</span>
                  <span>·</span>
                  <span>Q: {item.quantumBits}</span>
                </div>

                <p className="stdlib-desc">{item.description}</p>

                <div className="stdlib-actions">
                  <button
                    type="button"
                    className="stdlib-btn secondary"
                    title={`Insert \`import ${item.modulePath}\` only`}
                    onClick={() => onInsertPrimitive(item, "import_only")}
                  >
                    {imported ? "Imported" : "Import"}
                  </button>
                  <button
                    type="button"
                    className="stdlib-btn primary"
                    title={`Insert import + runnable ${item.name} snippet at cursor`}
                    onClick={() => onInsertPrimitive(item, "full")}
                  >
                    + Insert
                  </button>
                </div>
              </div>
            );
          })
        )}
      </div>
    </div>
  );
}
