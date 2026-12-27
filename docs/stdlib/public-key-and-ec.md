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

- `P256.G` (alias `P256.g` / `P256.generator()`) — canonical NIST P-256 base point
- `P256.O` (alias `P256.identity()`) — point at infinity (additive identity)
- `P256.Scalar` — scalar sampling domain `Z_n` (use with `<-$ P256.Scalar`)
- `P256.order() -> Int` — prime subgroup order `n`
- `P256.is_on_curve(P) -> Bool` — validates that point `P` lies on NIST P-256
- Point arithmetic: `P + Q`, `P - Q`, `P * s` / `s * P`, `-P`

#### Runnable Examples (ECDH Key Agreement, Identity & Curve Validation)

```oven
import std.ec.P256

test "P-256 ECDH, curve validation, and group laws":
  a <-$ P256.Scalar
  b <-$ P256.Scalar
  A = P256.G * a
  B = P256.G * b

  assert(P256.is_on_curve(A))
  assert(P256.is_on_curve(B))
  assert((B * a) == (A * b))
  assert((A + P256.O) == A)
  assert((A - A) == P256.O)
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

- `Ristretto255.G` (alias `Ristretto255.g` / `Ristretto255.generator()`) — canonical prime-order generator
- `Ristretto255.O` (alias `Ristretto255.identity()`) — group identity element
- `Ristretto255.Scalar` — prime-order scalar domain `Z_l`
- `Ristretto255.order() -> Int` · `Ristretto255.is_on_curve(P) -> Bool`
- Group arithmetic: `P + Q`, `P - Q`, `P * s` / `s * P`

#### Runnable Examples (DH Agreement & Pedersen-Style Linear Combination)

```oven
import std.ec.Ristretto255

test "Ristretto255 prime-order DH and linear combination":
  a <-$ Ristretto255.Scalar
  b <-$ Ristretto255.Scalar
  assert((Ristretto255.G * a) * b == (Ristretto255.G * b) * a)

  // Distributivity: s * (P + Q) == s * P + s * Q
  P = Ristretto255.G * 5
  Q = Ristretto255.G * 9
  assert(P + Q == Ristretto255.G * 14)
  assert(Ristretto255.is_on_curve(P + Q))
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

- `BLS12_381.G1`, `BLS12_381.G2`, `BLS12_381.GT` — canonical generators for `G1`, `G2`, and target group `GT`
- `BLS12_381.Scalar` · `BLS12_381.order() -> Int` — subgroup scalar domain & prime order `r`
- `BLS12_381.pairing(P: G1, Q: G2) -> GT` — computes asymmetric Type-III bilinear pairing `e(P, Q)`
- `BLS12_381.pairing_check(P1: G1, Q1: G2, P2: G1, Q2: G2) -> Bool` — checks `e(P1, Q1) == e(P2, Q2)` in one call

| Parameter | Type | Notes |
| :--- | :--- | :--- |
| `P` / `P1`, `P2` | `G1` point | First argument **must** be in `G1` (Type-III asymmetry) |
| `Q` / `Q1`, `Q2` | `G2` point | Second argument **must** be in `G2` |

#### Runnable Examples (Bilinearity & One-Call `pairing_check`)

```oven
import std.ec.BLS12_381

test "BLS12-381 bilinearity and pairing_check":
  sk <-$ BLS12_381.Scalar
  pk  = BLS12_381.G2 * sk
  H_m = BLS12_381.G1 * 12345   // Message point in G1
  sig = H_m * sk

  // Form 1: Explicit pairing equality
  assert(BLS12_381.pairing(sig, BLS12_381.G2) == BLS12_381.pairing(H_m, pk))

  // Form 2: Direct pairing_check(P1, Q1, P2, Q2)
  assert(BLS12_381.pairing_check(sig, BLS12_381.G2, H_m, pk))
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

- `batch_ec_mul(curve: P256 | Ristretto255, scalars: Int[*], device = "auto" | "cpu" | "gpu") -> Point[*]`

| Parameter | Type | Notes |
| :--- | :--- | :--- |
| `curve` | `P256` or `Ristretto255` | Curve namespace whose generator `curve.G` is multiplied |
| `scalars` | `Int[*]` | List of scalars `[s_0, s_1, ...]` |
| `device` *(named, optional)* | `"auto" \| "cpu" \| "gpu"` | Override CLI `--device` for this batch call |
| **Returns** | `Point[*]` | `[s_0 * curve.G, s_1 * curve.G, ...]` in identical order |

#### Runnable Examples (P-256 & Ristretto255 Batch Multiplication)

```oven
import std.ec.{P256, Ristretto255, batch_ec_mul}

test "Batch EC scalar multiplication across curves":
  pts = batch_ec_mul(P256, [3, 7, 42])
  assert(pts[0] == P256.G * 3)
  assert(pts[1] == P256.G * 7)
  assert(pts[2] == P256.G * 42)

  r_pts = batch_ec_mul(Ristretto255, [11, 29], device = "cpu")
  assert(r_pts[0] == Ristretto255.G * 11)
  assert(r_pts[1] == Ristretto255.G * 29)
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

- `ElGamal.keygen(curve?) -> (sk, pk)` — generates `(secret_scalar, public_point)`; `curve` defaults to `Ristretto255` (or pass `P256`)
- `ElGamal.encrypt(pk, m: Int) -> (c1, c2)` — exponential ElGamal ciphertext `(g^r, g^m * pk^r)`
- `ElGamal.decrypt(sk, ct, max_m?) -> Int` — decrypts `(c1, c2)` by small discrete-log search in `0..=max_m` (`max_m` defaults to `256`)
- `ElGamal.ThresholdExp(curve?)` — threshold additive-in-exponent ElGamal instance (`zero`, `hom_add`, `rerand_mul`, `partial_dec_with_proof`, `combine_dlog_small`)

| Parameter | Function | Default / Notes |
| :--- | :--- | :--- |
| `curve` *(optional)* | `ElGamal.keygen(curve?)` | `Ristretto255` (default) or `P256` |
| `sk`, `pk` | Returned by `keygen` | **Note order:** returns `(sk, pk)` — secret scalar first, public point second |
| `max_m` *(optional)* | `ElGamal.decrypt(sk, ct, max_m?)` | Defaults to `256`; raise `max_m` when decrypting larger sums (e.g., `1024`) |

#### Runnable Examples (Default Curve, Explicit `P256`, & Additive Homomorphism)

```oven
import std.crypto.ElGamal
import std.ec.P256

test "ElGamal default curve, explicit P-256, and homomorphic addition":
  // 1. Default curve (Ristretto255): returns (sk, pk)
  (sk, pk) = ElGamal.keygen()
  ct1 = ElGamal.encrypt(pk, 17)
  ct2 = ElGamal.encrypt(pk, 25)
  assert(ElGamal.decrypt(sk, ct1) == 17)

  // 2. Additive homomorphism in the exponent: (c1 + c1', c2 + c2') encrypts m1 + m2
  ct_sum = (ct1[0] + ct2[0], ct1[1] + ct2[1])
  assert(ElGamal.decrypt(sk, ct_sum) == 42)

  // 3. Explicit P-256 curve + custom max_m bound for larger plaintexts
  (sk_p, pk_p) = ElGamal.keygen(P256)
  ct_big = ElGamal.encrypt(pk_p, 350)
  assert(ElGamal.decrypt(sk_p, ct_big, 500) == 350)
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
