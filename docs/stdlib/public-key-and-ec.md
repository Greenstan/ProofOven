# Public-Key & Elliptic Curves (`P256`, `Ristretto255`, `BLS12_381`, `batch_ec_mul`, `ElGamal`, Planned RSA)

Prime-order elliptic curve groups, Type-III bilinear pairings, batch scalar multiplication, ElGamal encryption, and planned RSA-OAEP/PSS primitives.

> **Post-Quantum Note:** Every discrete-logarithm, pairing, and RSA primitive below is **broken (`0 b`) by a fault-tolerant quantum computer running Shor's algorithm**. For quantum-resistant key establishment, see [Post-Quantum Cryptography](post-quantum.md) (`MLKEM`) or combine classically with a hybrid combiner (`DDH | MLWE`).

---

## 1. `P256` (NIST P-256 / secp256r1)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(classical 128 b; quantum-broken by Shor)* |
| **Required Assumptions** | `DLOG(P256)`, `CDH(P256)`, `DDH(P256)` |
| **Concrete Security** | 128 b classical (Pollard-rho) · **0 b quantum** (Shor) |
| **Standards & Industry Use** | NIST FIPS 186-5, SEC 2; TLS 1.3, WebAuthn/FIDO2, Apple Secure Enclave, hardware TPMs |
| **Known Attacks & Pitfalls** | Invalid-curve attacks if deserialized points are not validated on-curve; ECDSA nonce reuse or biased nonce leaks `sk` via HNP lattice attack; Shor's algorithm breaks DLOG in polynomial quantum time |
| **ProofOven Detection** | `oven attack --pillar nt` catches ECDSA HNP / nonce reuse (`E_NONCE_REUSE`); `oven bake --quantum` rejects standalone `DDH`/`DLOG` with **`E_ADEQ_QUANTUM_BROKEN_ASSUMP`** |
| **Recommended Replacement** | Use `Ristretto255` for prime-order ZKP/PSI protocols; migrate to `MLKEM` (or hybrid `P256 + MLKEM`) for post-quantum security |

#### API & Signatures

- `P256.G` — canonical generator point
- `P256.Scalar` — scalar field domain `Z_n`
- `P256.Point` — curve point type supporting `+`, `-`, scalar multiplication `P * s` / `s * P`
- `P256.hash_to_curve(msg)` — hash arbitrary bytes to a valid `P256.Point`

#### Runnable Example

```oven
import std.ec.P256

test "P-256 ECDH key agreement":
  a <-$ P256.Scalar
  b <-$ P256.Scalar
  A = P256.G * a
  B = P256.G * b
  assert((B * a) == (A * b))
```

#### Further Reading

- [NIST FIPS 186-5 — Digital Signature Standard (DSS)](https://csrc.nist.gov/pubs/fips/186-5/final)
- [SEC 2 — Recommended Elliptic Curve Domain Parameters (secp256r1)](https://www.secg.org/sec2-v2.pdf)
- [SafeCurves — Choosing Safe Curves for Elliptic-Curve Cryptography](https://safecurves.cr.yp.to/)

---

## 2. `Ristretto255`

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(classical ~126 b; quantum-broken by Shor)* |
| **Required Assumptions** | Prime-order `DLOG(Ristretto255)`, `CDH`, `DDH` |
| **Concrete Security** | ~126 b classical (Pollard-rho on `2^252 + ...` prime subgroup) · **0 b quantum** (Shor) |
| **Standards & Industry Use** | RFC 9496; Signal, Bulletproofs, Zcash, FROST, OPRF/PSI protocols |
| **Known Attacks & Pitfalls** | Eliminates Curve25519 cofactor-8 small-subgroup/torsion bugs by construction; still vulnerable to Shor's quantum DLOG algorithm |
| **ProofOven Detection** | `oven bake --quantum` flags non-hybrid `DLOG`/`DDH` usage (`E_ADEQ_QUANTUM_BROKEN_ASSUMP`); `oven attack --pillar ros` detects concurrent Schnorr ROS misuse (`E_PROTO_CONCURRENT_ROS`) |
| **Recommended Replacement** | Recommended classical prime-order group; pair with `MLKEM` for hybrid post-quantum KEM |

#### API & Signatures

- `Ristretto255.G` — canonical prime-order generator
- `Ristretto255.Scalar` — scalar field `Z_l`
- `Ristretto255.Point` — prime-order group elements (`+`, `*`, `hash_to_curve`)

#### Runnable Example

```oven
import std.ec.Ristretto255

test "Ristretto255 prime-order DH":
  a <-$ Ristretto255.Scalar
  b <-$ Ristretto255.Scalar
  assert((Ristretto255.G * a) * b == (Ristretto255.G * b) * a)
```

#### Further Reading

- [IETF RFC 9496 — The ristretto255 and decaf448 Groups](https://datatracker.ietf.org/doc/html/rfc9496)
- [Mike Hamburg — Decaf: Eliminating Cofactors through Point Compression (CRYPTO 2015 / ePrint 2015/673)](https://eprint.iacr.org/2015/673)
- [curve25519-dalek — Rust Reference Implementation](https://github.com/dalek-cryptography/curve25519-dalek)

---

## 3. `BLS12_381` (Type-III Bilinear Pairing)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(classical ~126–128 b; quantum-broken by Shor)* |
| **Required Assumptions** | `SXDH`, `co-CDH`, `DLIN`, `q-SDH` (for KZG/Groth16) on asymmetric Type-III pairing `e: G1 x G2 -> GT` |
| **Concrete Security** | ~126–128 b classical (TNFS on `F_p^12`) · **0 b quantum** (Shor) |
| **Standards & Industry Use** | IETF BLS Signatures draft, RFC 9380; Ethereum 2.0 consensus, Zcash Sapling, Filecoin, KZG/Groth16/PLONK |
| **Known Attacks & Pitfalls** | **Rogue-key attacks** on aggregated BLS signatures if Proof-of-Possession (PoP) or distinct-message domain separation is omitted; subgroup checks required on `G1`/`G2` |
| **ProofOven Detection** | `oven bake` enforces Type-III asymmetry (no spurious `G2 -> G1` isomorphism) and flags quantum misuse (`E_ADEQ_QUANTUM_BROKEN_ASSUMP`) |
| **Recommended Replacement** | For quantum-resistant signatures or ZKPs, migrate to `ML-DSA`/`SLH-DSA` or hash-based `FRI`/STARKs |

#### API & Signatures

- `BLS12_381.G1_gen`, `BLS12_381.G2_gen`, `BLS12_381.Scalar`
- `BLS12_381.hash_to_g1(msg)` — hash message into `G1`
- `BLS12_381.pair(P: G1, Q: G2) -> GT` — bilinear pairing `e(P, Q)`

#### Runnable Example

```oven
import std.ec.BLS12_381

test "BLS12-381 bilinearity check":
  sk <-$ BLS12_381.Scalar
  pk  = BLS12_381.G2_gen * sk
  H_m = BLS12_381.hash_to_g1("hello bls")
  sig = H_m * sk
  assert(BLS12_381.pair(sig, BLS12_381.G2_gen) == BLS12_381.pair(H_m, pk))
```

#### Further Reading

- [IETF RFC 9380 — Hashing to Elliptic Curves](https://datatracker.ietf.org/doc/html/rfc9380)
- [IETF CFRG — Pairing-Friendly Curves Draft (BLS12-381)](https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-pairing-friendly-curves)
- [Boneh, Drijvers & Neven — Compact Multi-Signatures for Smaller Blockchains (Rogue-Key Defenses, ePrint 2018/483)](https://eprint.iacr.org/2018/483)

---

## 4. `batch_ec_mul`

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(inherits security of underlying curve; classical 126–128 b / 0 b quantum)* |
| **Required Assumptions** | Same as selected curve (`P256` or `Ristretto255`) |
| **Concrete Security** | 128 b (`P256`) / 126 b (`Ristretto255`) classical · **0 b quantum** (Shor) |
| **Standards & Industry Use** | Batched PSI blinding, Pedersen vector commitments, multi-scalar multiplication (MSM) |
| **Known Attacks & Pitfalls** | Zero scalars produce identity point; GPU offload must not be assumed to hide host timing side-channels on secret batch sizes |
| **ProofOven Detection** | Tier-A CPU/GPU accelerated kernel (`--device auto\|cpu\|gpu`); emits `W_GPU_FALLBACK_CPU` when falling back to bit-exact CPU |
| **Recommended Replacement** | N/A — canonical batch curve multiplication kernel |

#### API & Signatures

- `batch_ec_mul(curve: P256 | Ristretto255, scalars: Int[*]) -> Point[*]` — computes `[s * curve.G | s in scalars]` in parallel

#### Runnable Example

```oven
import std.ec.{P256, batch_ec_mul}

test "Batch EC scalar multiplication":
  pts = batch_ec_mul(P256, [3, 7, 42])
  assert(pts[0] == P256.G * 3)
  assert(pts[1] == P256.G * 7)
  assert(pts[2] == P256.G * 42)
```

#### Further Reading

- [N. Pippenger — On the Evaluation of Powers and Monomials (SIAM J. Comput., 1980)](https://epubs.siam.org/doi/10.1137/0209022)
- [arkworks — Multi-Scalar Multiplication (MSM) Design](https://github.com/arkworks-rs/algebra)

---

## 5. `ElGamal` (Standard & Threshold Exponential ElGamal)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(IND-CPA only — malleable by design! 126–128 b classical / 0 b quantum)* |
| **Required Assumptions** | `DDH(G)` for IND-CPA; `+ ROM` / `DLOG(G)` for Threshold Chaum-Pedersen DLEQ proofs |
| **Concrete Security** | 126–128 b classical (over `Ristretto255`/`P256`) · **0 b quantum** (Shor) |
| **Standards & Industry Use** | E-voting (Helios/ElectionGuard), PSI-CA, PSI-SUM, threshold homomorphic tallying |
| **Known Attacks & Pitfalls** | **Not IND-CCA2** (homomorphic malleability lets an attacker re-randomize or scale ciphertexts unless wrapped with ZKP/Fujisaki-Okamoto); Exponential ElGamal decryption requires small-domain BSGS/Pollard-kangaroo DLOG; reusing randomness `r` leaks `m1 / m2` |
| **ProofOven Detection** | `oven attack --pillar proto` flags nonce reuse (`E_NONCE_REUSE`) and missing decryption/encryption ZKP verification (`W_MISSING_ZKP_VFY`); `oven bake --quantum` emits `E_ADEQ_QUANTUM_BROKEN_ASSUMP` |
| **Recommended Replacement** | Use `ElGamal` only where homomorphic/re-randomizable properties are required (paired with `ZKP`); for general encryption/KEM use `MLKEM` + AEAD |

#### API & Signatures

- `ElGamal.keygen()` -> `(pk, sk)`
- `ElGamal.encrypt(pk, m)` -> `ct` · `ElGamal.decrypt(sk, ct)` -> `m`
- `ElGamal.ThresholdExp(G, t-of-n)` — additive-in-exponent threshold ElGamal (`hom_add`, `rerand_mul`, `partial_dec_with_proof`, `combine_dlog_small`)

#### Runnable Example

```oven
import std.crypto.ElGamal

test "ElGamal encrypt and decrypt round-trip":
  kp = ElGamal.keygen()
  pk = kp[0]
  sk = kp[1]
  ct = ElGamal.encrypt(pk, 42)
  assert(ElGamal.decrypt(sk, ct) == 42)
```

#### Further Reading

- [Taher ElGamal — A Public Key Cryptosystem and a Signature Scheme Based on Discrete Logarithms (IEEE TIT, 1985)](https://ieeexplore.ieee.org/document/1057074)
- [Boneh & Shoup — Ch. 11: Public Key Encryption (ElGamal & DDH)](https://toc.cryptobook.us/)
- [Chaum & Pedersen — Wallet Databases with Observers (DLEQ Proofs, CRYPTO 1992)](https://link.springer.com/chapter/10.1007/3-540-48071-4_7)

---

## 6. Planned Classical Public-Key Primitives (`RSA-OAEP`, `RSA-PSS`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(planned stdlib; `>= 3072`-bit modulus required; quantum-broken by Shor)* |
| **Required Assumptions** | `RSA(N)` + `ROM` (MGF1 / SHA-256) |
| **Concrete Security** | 112 b (2048 b, legacy transition), 128 b (3072 b), 140 b (4096 b) classical (GNFS) · **0 b quantum** (Shor) |
| **Standards & Industry Use** | RFC 8017 (PKCS#1 v2.2), NIST SP 800-56B / FIPS 186-5; TLS certificates, S/MIME, code signing |
| **Known Attacks & Pitfalls** | Never use textbook RSA (`std.legacy.TextbookRSA` -> `BROKEN`, Hastad/Coppersmith/malleability) or PKCS#1 v1.5 encryption (Bleichenbacher padding oracle -> `W_LEGACY_PRIMITIVE`); small `d` enables Wiener/Boneh-Durfee attacks |
| **ProofOven Detection** | `oven attack --pillar nt` runs Hastad broadcast, Coppersmith, and Wiener/Boneh-Durfee attacks; `oven check` flags `TextbookRSA` with `W_BROKEN_PRIMITIVE` |
| **Recommended Replacement** | Prefer `MLKEM` (for KEM) and `Ed25519` / `ML-DSA` (for signatures) in new protocols |

#### API & Signatures *(Planned)*

- `RSA_OAEP.encrypt(pk, msg, label)` / `RSA_OAEP.decrypt(sk, ct, label)`
- `RSA_PSS.sign(sk, msg)` / `RSA_PSS.verify(pk, msg, sig)`

#### Runnable Example *(Modular RSA core arithmetic)*

```oven
import std.math.{mod_pow, mod_inv}

test "RSA modular trapdoor core (toy educational modulus)":
  p = 61
  q = 53
  n = p * q
  phi = (p - 1) * (q - 1)
  e = 17
  d = mod_inv(e, phi)
  m = 65
  c = mod_pow(m, e, n)
  assert(mod_pow(c, d, n) == m)
```

#### Further Reading

- [IETF RFC 8017 — PKCS #1: RSA Cryptography Specifications Version 2.2 (OAEP & PSS)](https://datatracker.ietf.org/doc/html/rfc8017)
- [Dan Boneh — Twenty Years of Attacks on the RSA Cryptosystem (AMS Notices, 1999)](https://crypto.stanford.edu/~dabo/papers/RSA-survey.pdf)
