# Public-Key & Elliptic Curves (`P256`, `P384`, `Ristretto255`, `BLS12_381`, `batch_ec_mul`, `ElGamal`, `Rabin`, `GoldwasserMicali`, `Paillier`, `goldreich_levin_bit`, `RSA_OAEP`, `RSA_PSS`)

Prime-order elliptic curve groups, Type-III bilinear pairings, batch scalar multiplication, ElGamal encryption, factoring/QR/DCR public-key primitives (`Rabin`, `GoldwasserMicali`, `Paillier`), the Goldreich-Levin hard-core predicate, and concrete `#![forbid(unsafe_code)]` RFC 8017 `RSA_OAEP` and `RSA_PSS` primitives.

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

- [NIST FIPS 186-5: Digital Signature Standard (DSS)](https://csrc.nist.gov/pubs/fips/186-5/final)
- [SEC 2: Recommended Elliptic Curve Domain Parameters (secp256r1)](https://www.secg.org/sec2-v2.pdf)
- [SafeCurves: Choosing Safe Curves for Elliptic-Curve Cryptography](https://safecurves.cr.yp.to/)

---

## 1b. `P384` / `Curve.P384` (NIST P-384 / secp384r1)

Implemented concretely in pure Rust (`#![forbid(unsafe_code)]`, `STD-01`) over the FIPS 186-5 / SEC 2 `secp384r1` curve (`p = 2^384 - 2^128 - 2^96 + 2^32 - 1`), wired identically under `P384`, `Curve.P384`, and `std.ec.P384`.

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(pure-Rust `secp384r1`; classical 192 b; quantum-broken by Shor)* |
| **Required Assumptions** | `DLOG(P384)`, `CDH(P384)`, `DDH(P384)` |
| **Concrete Security** | 192 b classical (Pollard-rho ECDLP) · **0 b quantum** (Shor) |
| **Standards & Industry Use** | NIST FIPS 186-5, SEC 2 (`secp384r1`), CNSA 1.0, TLS 1.3; high-margin classical curve for non-tight multi-round hybrid reductions (`U` users or `delta` rounds) |
| **Known Attacks & Pitfalls** | Off-curve points must be rejected on deserialization (`P384.from_bytes` enforces on-curve validation); vulnerable to Shor's algorithm |
| **ProofOven Detection** | `oven bake --quantum` rejects standalone `DDH(P384)`/`DLOG(P384)` with **`E_ADEQ_QUANTUM_BROKEN_ASSUMP`** |
| **Recommended Replacement** | Recommended high-margin classical NIST curve; migrate to `MLKEM` (or hybrid `DDH(P384) \| MLWE`) for post-quantum security |

#### API & Signatures

- `P384.G` (alias `P384.generator()`, `Curve.P384.generator()`, `std.ec.P384.generator()`) : canonical `secp384r1` base point
- `P384.O` (alias `P384.identity()`, `Curve.P384.identity()`) : point at infinity (additive identity)
- `P384.prime() -> Int` : base field prime `p`
- `P384.order() -> Int` : prime subgroup order `n`
- `P384.is_on_curve(P) -> Bool` : validates that `P` is a valid `secp384r1` point (rejects points from other curves such as `P256.G`)
- `P384.add(P, Q)`, `P384.neg(P)`, `P384.mul(s, P)`, `P384.scalar_mul(P, s)` plus infix `P + Q`, `P - Q`, `s * P`, `P * s`, `-P`
- `P384.to_bytes(P) -> Byte[*]` : SEC1 encoding (97-byte uncompressed `0x04 || x || y`, or 1-byte `0x00` for infinity)
- `P384.from_bytes(bs: Byte[*]) -> Point` : decodes uncompressed (97-byte), compressed (49-byte `0x02`/`0x03`), or infinity (1-byte `0x00`) SEC1 encodings and rejects off-curve bytes

#### Runnable Example (NIST P-384 Group Laws & SEC1 Serialization)

```oven
import std.ec.P384

test "P-384 secp384r1 group laws and SEC1 roundtrip":
  G = Curve.P384.generator()
  O = Curve.P384.identity()
  n = Curve.P384.order()

  assert(G == P384.G and P384.is_on_curve(G))
  assert(!P384.is_on_curve(P256.G))
  assert(n * G == O)
  assert(G + G == 2 * G)

  bs = P384.to_bytes(G)
  assert(len(bs) == 97 and P384.from_bytes(bs) == G)
```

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

## 3. `BLS12_381` (Concrete `ark-bls12-381` Type-III Bilinear Pairing)

Implemented concretely via `ark-bls12-381` under `#![forbid(unsafe_code)]` (zero symbolic mocks), with canonical compressed encodings (`48`-byte `G1`, `96`-byte `G2`, `576`-byte `GT`) and full prime-order subgroup validation on deserialization.

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(concrete `ark-bls12-381`, `#![forbid(unsafe_code)]`; classical ~126–128 b; quantum-broken by Shor)* |
| **Required Assumptions** | `SXDH`, `co-CDH`, `DLIN`, `q-SDH` (for KZG/Groth16) on asymmetric Type-III pairing `e: G1 x G2 -> GT` |
| **Concrete Security** | ~126–128 b classical (TNFS on `F_p^12`) · **0 b quantum** (Shor) |
| **Standards & Industry Use** | IETF BLS Signatures draft, RFC 9380; Ethereum 2.0 consensus, Zcash Sapling, Filecoin, KZG/Groth16/PLONK |
| **Known Attacks & Pitfalls** | **Rogue-key attacks** on aggregated BLS signatures if Proof-of-Possession (PoP) or distinct-message domain separation is omitted; subgroup checks required on `G1`/`G2` (enforced automatically on all deserialized points) |
| **ProofOven Detection** | `oven bake` enforces Type-III asymmetry (no spurious `G2 -> G1` isomorphism) and flags quantum misuse (`E_ADEQ_QUANTUM_BROKEN_ASSUMP`) |
| **Recommended Replacement** | For quantum-resistant signatures or ZKPs, migrate to `ML-DSA`/`SLH-DSA` or hash-based `FRI`/STARKs |

#### API & Signatures

- **Generators & Identities:**
  - `BLS12_381.G1`, `BLS12_381.G2`, `BLS12_381.GT` — canonical generators for `G1`, `G2`, and target group `GT`
  - `BLS12_381.g1()` / `BLS12_381.generator_g1() -> G1`, `BLS12_381.g2()` / `BLS12_381.generator_g2() -> G2`
  - `BLS12_381.identity_g1() -> G1`, `BLS12_381.identity_g2() -> G2`, `BLS12_381.gt_identity() -> GT`, `BLS12_381.is_gt_identity(x: GT) -> Bool`
- **Scalars & Group Arithmetic:**
  - `BLS12_381.Scalar` · `BLS12_381.order() -> Int` · `BLS12_381.is_on_curve(P) -> Bool` (enforces prime-order subgroup check on `G1`/`G2`/`GT`)
  - `BLS12_381.add_g1(P: G1, Q: G1) -> G1`, `BLS12_381.add_g2(P: G2, Q: G2) -> G2`
  - `BLS12_381.scalar_mul_g1(P: G1, s: Int) -> G1`, `BLS12_381.scalar_mul_g2(Q: G2, s: Int) -> G2` (also supports infix `+`, `-`, `*`)
  - `BLS12_381.gt_mul(a: GT, b: GT) -> GT`, `BLS12_381.gt_pow(a: GT, s: Int) -> GT`
- **Type-III Pairings & BLS Short Signatures:**
  - `BLS12_381.pair(P: G1, Q: G2) -> GT` (alias `BLS12_381.pairing(P, Q)`) — computes asymmetric Type-III bilinear pairing `e(P, Q)`
  - `BLS12_381.pairing_check(P1: G1, Q1: G2, P2: G1, Q2: G2) -> Bool` — checks `e(P1, Q1) == e(P2, Q2)` in one call
  - `BLS12_381.hash_to_g1(msg: Str | Byte[*], dst?: Str | Byte[*]) -> G1` : RFC 9380 `hash_to_curve` using `expand_message_xmd(SHA-256)`, Simplified SWU mapping, 11-isogeny, and cofactor clearing into prime-order `G1` (`STD-20`). Defaults to the IETF BLS signature DST `"BLS_SIG_BLS12381G1_XMD:SHA-256_SSWU_RO_"`, and accepts an optional custom `dst` matching RFC 9380 Appendix J.9.1 test vectors
  - `BLS12_381.sign(sk: Int, msg: Str | Byte[*]) -> G1` : computes BLS signature `sig = sk * hash_to_g1(msg)`
  - `BLS12_381.verify(pk: G2, msg: Str | Byte[*], sig: G1) -> Bool` : rejects identity `pk` and invalid subgroup encodings, then verifies `e(sig, G2) == e(hash_to_g1(msg), pk)`

| Parameter | Type | Notes |
| :--- | :--- | :--- |
| `P` / `P1`, `P2` | `G1` point | First argument **must** be in `G1` (Type-III asymmetry) |
| `Q` / `Q1`, `Q2` | `G2` point | Second argument **must** be in `G2` |

#### Runnable Examples (Bilinearity, `pairing_check`, & Concrete BLS Signatures)

```oven
import std.ec.BLS12_381

test "BLS12-381 concrete Type-3 pairings and BLS short signatures":
  g1 = BLS12_381.g1()
  g2 = BLS12_381.g2()

  // Bilinearity & non-degeneracy: e(a * G1, b * G2) == e(G1, G2)^(a * b)
  a = 123456789
  b = 987654321
  gt_gen = BLS12_381.pair(g1, g2)
  assert(!BLS12_381.is_gt_identity(gt_gen))
  assert(BLS12_381.pair(BLS12_381.scalar_mul_g1(g1, a), BLS12_381.scalar_mul_g2(g2, b)) == BLS12_381.gt_pow(gt_gen, a * b))
  assert(BLS12_381.pairing_check(BLS12_381.G1 * a, BLS12_381.G2 * b, BLS12_381.G1 * (a * b), g2))

  // Concrete BLS short signature: e(sig, G2) == e(H(m), pk)
  sk = 424242424242
  pk = BLS12_381.scalar_mul_g2(g2, sk)
  msg = "ProofOven BLS12-381 signature"
  sig = BLS12_381.sign(sk, msg)
  assert(BLS12_381.verify(pk, msg, sig))
  assert(!BLS12_381.verify(pk, "tampered", sig))
  assert(!BLS12_381.verify(BLS12_381.identity_g2(), msg, sig))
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

- `ElGamal.keygen(curve?) -> (pk, sk)` — generates `(public_point, secret_scalar)`; `curve` defaults to `Ristretto255` (or pass `P256`); unknown curves raise an error (`STD-15`). `ElGamal` is declared as `scheme ElGamal is PKE` (Phase 11 Step 8b).
- `ElGamal.encrypt(pk, m: Int) -> (c1, c2)` — exponential ElGamal ciphertext `(g^r, g^m * pk^r)`
- `ElGamal.decrypt(sk, ct, max_m?) -> Int` — decrypts `(c1, c2)` by small discrete-log search in `0..=max_m` (`max_m` defaults to `256`)
- `ElGamal.ThresholdExp(curve?, threshold?)` : real cryptographic threshold additive-in-exponent ElGamal (`STD-06`) supporting `Ristretto255` (default), `P256`, and `Curve.P384` with zero ambient variable coupling:
  - `enc.keygen() -> (pk, sk_s, sk_l)` : additive 2-of-2 secret key shares with joint public key `pk = (sk_s + sk_l) * G`
  - `enc.zero()`, `enc.encrypt(pk, m) -> (ct, wit)`, `enc.encrypt_batch(pk, vec) -> (batch_ct, wit)`
  - `enc.hom_add(ct1, ct2)`, `enc.rerand_mul(pk, ct_or_batch, scalar_or_weights)` : real curve re-randomization, scalar scaling, and homomorphic inner products
  - `enc.partial_dec_with_proof(sk_share, ct, domain_tag?) -> (d_r, pi)` : partial decryption paired with a Chaum-Pedersen DLEQ proof bound to `domain_tag`
  - `enc.verify_partial_dec(d_r, pi, domain_tag?) -> Bool` : verifies the Chaum-Pedersen DLEQ proof and domain tag
  - `enc.combine_dlog_small(sk_other, d_r, m_max?) -> Int` : combines the second key share and recovers small plaintexts via Baby-Step Giant-Step (BSGS) discrete-log search in `0..=m_max` (returns an error cleanly if outside `0..=m_max`)

| Parameter | Function | Default / Notes |
| :--- | :--- | :--- |
| `curve` *(optional)* | `ElGamal.keygen(curve?)` | `Ristretto255` (default) or `P256`; unsupported curves error |
| `pk`, `sk` | Returned by `keygen` | **Note order:** returns `(pk, sk)` — public point first, secret scalar second (standard PKE `keygen` tuple order) |
| `max_m` *(optional)* | `ElGamal.decrypt(sk, ct, max_m?)` | Defaults to `256`; raise `max_m` when decrypting larger sums (e.g., `1024`) |

#### Runnable Examples (Default Curve, Explicit `P256`, & Additive Homomorphism)

```oven
import std.crypto.ElGamal
import std.ec.P256

test "ElGamal default curve, explicit P-256, and homomorphic addition":
  // 1. Default curve (Ristretto255): returns (pk, sk)
  (pk, sk) = ElGamal.keygen()
  ct1 = ElGamal.encrypt(pk, 17)
  ct2 = ElGamal.encrypt(pk, 25)
  assert(ElGamal.decrypt(sk, ct1) == 17)

  // 2. Additive homomorphism in the exponent: (c1 + c1', c2 + c2') encrypts m1 + m2
  ct_sum = (ct1[0] + ct2[0], ct1[1] + ct2[1])
  assert(ElGamal.decrypt(sk, ct_sum) == 42)

  // 3. Explicit P-256 curve + custom max_m bound for larger plaintexts
  (pk_p, sk_p) = ElGamal.keygen(P256)
  ct_big = ElGamal.encrypt(pk_p, 350)
  assert(ElGamal.decrypt(sk_p, ct_big, 500) == 350)
```

#### Further Reading

- [Taher ElGamal — A Public Key Cryptosystem and a Signature Scheme Based on Discrete Logarithms (IEEE TIT, 1985)](https://ieeexplore.ieee.org/document/1057074)
- [Boneh & Shoup — Ch. 11: Public Key Encryption (ElGamal & DDH)](https://toc.cryptobook.us/)
- [Chaum & Pedersen — Wallet Databases with Observers (DLEQ Proofs, CRYPTO 1992)](https://link.springer.com/chapter/10.1007/3-540-48071-4_7)

---

## 6. `Rabin` (Blum-Integer Trapdoor Permutation)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(provably equivalent to Integer Factoring for OWF/TDP; raw squaring is NOT IND-CCA; quantum-broken by Shor)* |
| **Required Assumptions** | Integer Factoring (`FACT`) of Blum modulus $n = p \cdot q$ with $p \equiv q \equiv 3 \pmod 4$ |
| **Concrete Security** | Matches GNFS factoring security (~128 b at 3072-bit $n$; default `bits = 64` in `keygen` is for fast pedagogical/test execution) · **0 b quantum** (Shor) |
| **Standards & Industry Use** | Rabin (1979), Katz-Lindell, Boneh-Shoup; foundational factoring-equivalent trapdoor permutation and Rabin-Williams signatures (IEEE P1363) |
| **Known Attacks & Pitfalls** | **Chosen-ciphertext factoring attack:** an unrestricted decryption oracle returning a random square root immediately factors $n$ via $\gcd(x - x', n)$; raw $x^2 \bmod n$ is deterministic and malleable (requires OAEP/redundancy padding for PKE) |
| **ProofOven Detection** | `oven bake --quantum` rejects factoring-based assumptions with `E_ADEQ_QUANTUM_BROKEN_ASSUMP`; small pedagogical moduli (`<= 512` bits) are intended for testing/reductions only |
| **Recommended Replacement** | Use `Rabin` for factoring-reduction proofs and pedagogy; for production KEM use `MLKEM` |

#### API & Signatures

- `Rabin.keygen(bits?: Nat) -> (n, (p, q))` — generates a Blum modulus $n = p \cdot q$ with $p \equiv q \equiv 3 \pmod 4$ (`bits` defaults to `64`, range `16..=512`)
- `Rabin.eval(n: Int, x: Int) -> Int` — evaluates the squaring trapdoor function $y = x^2 \bmod n$
- `Rabin.invert(p: Int, q: Int, y: Int) -> Int` (or `Rabin.invert((p, q), y: Int) -> Int`) — computes a modular square root of $y \bmod n$ via CRT using $(p+1)/4$ and $(q+1)/4$

#### Runnable Example (Blum-Integer Squaring & CRT Inversion)

```oven
import std.crypto.Rabin

test "Rabin trapdoor squaring and Blum-prime inversion":
  (n, sk) = Rabin.keygen(64)
  (p, q)  = sk
  x = 1234567
  y = Rabin.eval(n, x)

  r1 = Rabin.invert(p, q, y)
  r2 = Rabin.invert(sk, y)
  assert(r1 == r2)
  assert(Rabin.eval(n, r1) == y)
```

#### Further Reading

- [M. O. Rabin — Digitalized Signatures and Public-Key Functions as Intractable as Factorization (MIT LCS TR-212, 1979)](https://publications.csail.mit.edu/lcs/pubs/pdf/MIT-LCS-TR-212.pdf)
- [Katz & Lindell — Ch. 13: Trapdoor Permutations & Factoring](https://www.cs.umd.edu/~jkatz/imc.html)

---

## 7. `GoldwasserMicali` (XOR-Homomorphic QR Public-Key Encryption)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(IND-CPA under Quadratic Residuosity; NOT IND-CCA2 — XOR-homomorphic by design; quantum-broken by Shor)* |
| **Required Assumptions** | Quadratic Residuosity (`QR`) assumption modulo $n = p \cdot q$ |
| **Concrete Security** | Matches factoring/QR security (~128 b at 3072-bit $n$; default `bits = 64` in `keygen` is for fast testing/pedagogy) · **0 b quantum** (Shor) |
| **Standards & Industry Use** | Goldwasser & Micali (STOC 1982 / JCSS 1984); first provably semantically secure (IND-CPA) PKE scheme; PIR and XOR-homomorphic protocols |
| **Known Attacks & Pitfalls** | **High ciphertext expansion** (1 bit expands to a full $\log_2 n$-bit integer); **malleable** (multiplying ciphertexts modulo $n$ XORs plaintexts, so never use raw GM for IND-CCA); reusing randomness leaks bit equality |
| **ProofOven Detection** | `oven bake --quantum` rejects `QR`/factoring assumptions with `E_ADEQ_QUANTUM_BROKEN_ASSUMP` |
| **Recommended Replacement** | Use `GoldwasserMicali` for XOR-homomorphic / semantic-security teaching & reductions; for general encryption use `MLKEM` + AEAD |

#### API & Signatures

- `GoldwasserMicali.keygen(bits?: Nat) -> (pk, sk)` — returns `pk = (n, x)` (where $x$ is a quadratic non-residue with Jacobi symbol $+1$) and `sk = (p, q)` (`bits` defaults to `64`, range `16..=512`)
- `GoldwasserMicali.encrypt(pk, bit: Int | Bool) -> Int` — samples coprime $r \in \mathbb{Z}_n^*$ and returns $r^2 \bmod n$ (`bit = 0`) or $r^2 \cdot x \bmod n$ (`bit = 1`)
- `GoldwasserMicali.decrypt(sk, ct: Int) -> Int` — returns `0` if `ct` is a quadratic residue mod $p$, else `1`

#### Runnable Example (Semantic Security & XOR Homomorphism)

```oven
import std.crypto.GoldwasserMicali

test "Goldwasser-Micali encryption and XOR homomorphism":
  (pk, sk) = GoldwasserMicali.keygen(64)
  (n, _x)  = pk

  c0 = GoldwasserMicali.encrypt(pk, 0)
  c1 = GoldwasserMicali.encrypt(pk, 1)
  assert(GoldwasserMicali.decrypt(sk, c0) == 0)
  assert(GoldwasserMicali.decrypt(sk, c1) == 1)

  // Multiplicative ciphertext combination XORs the encrypted bits: 1 xor 1 == 0
  c_xor = (c1 * c1) % n
  assert(GoldwasserMicali.decrypt(sk, c_xor) == 0)
  assert(GoldwasserMicali.decrypt(sk, (c0 * c1) % n) == 1)
```

#### Further Reading

- [Goldwasser & Micali — Probabilistic Encryption (JCSS 1984)](https://groups.csail.mit.edu/cis/pubs/shafi/1984-jcss.pdf)

---

## 8. `Paillier` (Additively Homomorphic DCR Public-Key Encryption)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(IND-CPA under Decisional Composite Residuosity; NOT IND-CCA2 — additively homomorphic by design; quantum-broken by Shor)* |
| **Required Assumptions** | Decisional Composite Residuosity (`DCR`) modulo $n^2$ |
| **Concrete Security** | Matches GNFS factoring security (~128 b at 3072-bit $n$; default `bits = 64` in `keygen` is for fast testing/pedagogy) · **0 b quantum** (Shor) |
| **Standards & Industry Use** | Paillier (EUROCRYPT 1999); threshold ECDSA (GG18/GG20/CGGMP), e-voting tallying, privacy-preserving analytics / federated aggregation |
| **Known Attacks & Pitfalls** | **Not IND-CCA2** (homomorphic malleability lets an attacker add/scale encrypted values unless paired with ZK proofs); **small-subgroup / non-Blum key-validation attacks** in threshold ECDSA if key-generation ZKPs are omitted |
| **ProofOven Detection** | `oven attack --pillar proto` flags missing ZKP verification (`W_MISSING_ZKP_VFY`); `oven bake --quantum` emits `E_ADEQ_QUANTUM_BROKEN_ASSUMP` |
| **Recommended Replacement** | Use `Paillier` when additive homomorphism over $\mathbb{Z}_n$ is required (paired with range/knowledge ZKPs); for general KEM use `MLKEM` |

#### API & Signatures

- `Paillier.keygen(bits?: Nat) -> (pk, sk)` — returns `pk = (n, g)` (with $g = n + 1$) and `sk = (n, lambda, mu)` (`bits` defaults to `64`, range `16..=512`)
- `Paillier.encrypt(pk, m: Int) -> Int` — samples coprime $r \in \mathbb{Z}_n^*$ and computes $g^m \cdot r^n \bmod n^2$
- `Paillier.decrypt(sk, ct: Int) -> Int` — computes $L(\mathrm{ct}^\lambda \bmod n^2) \cdot \mu \bmod n$ where $L(u) = (u - 1) / n$

#### Runnable Example (Encryption & Additive Homomorphism)

```oven
import std.crypto.Paillier
import std.math.mod_pow

test "Paillier encryption, additive homomorphism, and scalar multiplication":
  (pk, sk) = Paillier.keygen(64)
  (n, _g)  = pk
  n2 = n * n

  c1 = Paillier.encrypt(pk, 19)
  c2 = Paillier.encrypt(pk, 23)
  assert(Paillier.decrypt(sk, c1) == 19)

  // Additive homomorphism: Enc(m1) * Enc(m2) mod n^2 == Enc(m1 + m2 mod n)
  c_sum = (c1 * c2) % n2
  assert(Paillier.decrypt(sk, c_sum) == 42)

  // Plaintext scalar multiplication: Enc(m1)^3 mod n^2 == Enc(3 * m1 mod n)
  c_scaled = mod_pow(c1, 3, n2)
  assert(Paillier.decrypt(sk, c_scaled) == 57)
```

#### Further Reading

- [Pascal Paillier — Public-Key Cryptosystems Based on Composite Degree Residuosity Classes (EUROCRYPT 1999)](https://link.springer.com/chapter/10.1007/3-540-48910-X_16)

---

## 9. `goldreich_levin_bit` (Hard-Core Predicate)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(universal hard-core predicate for any one-way function `f`)* |
| **Required Assumptions** | One-Way Function (`OWF`) / One-Way Permutation (`OWP`) for `f(x)` with fresh uniform public randomness `r` |
| **Concrete Security** | Information-theoretic list-decoding reduction: any predictor with advantage `eps` recovers `x` in `poly(n, 1/eps)` queries |
| **Standards & Industry Use** | Goldreich & Levin (STOC 1989); Blum-Micali / generic PRG from any OWP, hardcore bit extraction in formal reductions |
| **Known Attacks & Pitfalls** | `r` MUST be sampled uniformly and independently of `x`; leaking multiple inner products $\langle x, r_i \rangle$ for the same `x` reduces to linear Gaussian elimination over $\mathbb{F}_2$ |
| **ProofOven Detection** | Usable directly in `std.crypto` for PRG/hard-core predicate proofs and game-hopping reductions |
| **Recommended Replacement** | N/A — canonical hard-core predicate building block |

#### API & Signatures

- `goldreich_levin_bit(x, r) -> Int` — computes the $\mathbb{F}_2$ inner product $\langle x, r \rangle \bmod 2 \in \{0, 1\}$. Supports equal-length `Byte[*]` (`hex"..."`), equal-length bit `List`/`Tuple`, or `Int`/`BigInt` inputs.

#### Runnable Example (Bytes, Bit-Vectors & Integers)

```oven
import std.crypto.goldreich_levin_bit

test "Goldreich-Levin hard-core predicate across input types":
  // 1. Equal-length bit vectors: 1*1 + 0*1 + 1*0 + 1*1 = 2 == 0 (mod 2)
  assert(goldreich_levin_bit([1, 0, 1, 1], [1, 1, 0, 1]) == 0)
  assert(goldreich_levin_bit([1, 0, 1, 1], [1, 0, 0, 0]) == 1)

  // 2. Equal-length byte strings
  b = goldreich_levin_bit(hex"f0aa", hex"1101")
  assert(b == 0 or b == 1)

  // 3. Integers: popcount(0b1011 & 0b1101) = popcount(0b1001) = 2 -> 0
  assert(goldreich_levin_bit(11, 13) == 0)
```

#### Further Reading

- [Goldreich & Levin — A Hard-Core Predicate for All One-Way Functions (STOC 1989)](https://dl.acm.org/doi/10.1145/73007.73010)
- [Katz & Lindell — Ch. 8: Hard-Core Predicates from Any One-Way Function](https://www.cs.umd.edu/~jkatz/imc.html)

---

## 10. RFC 8017 RSA Primitives (`RSA_OAEP`, `RSA_PSS`)

Implemented concretely in pure Rust under `#![forbid(unsafe_code)]` (with `MGF1-SHA256`, randomized OAEP/PSS encoding, constant-time/label-bound OAEP unpadding, and `wasm32` support) under `std.pk.{RSA_OAEP, RSA_PSS}`.

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(concrete `#![forbid(unsafe_code)]` RFC 8017; minimum & default `2048`-bit modulus up to `4096` bits; `>= 3072`-bit recommended for 128-bit production security; quantum-broken by Shor)* |
| **Required Assumptions** | `RSA(N)` + `ROM` (`MGF1-SHA256`) |
| **Concrete Security** | 112 b (2048 b, legacy transition), 128 b (3072 b), 140 b (4096 b) classical (GNFS) · **0 b quantum** (Shor) |
| **Standards & Industry Use** | RFC 8017 (PKCS#1 v2.2), NIST SP 800-56B / FIPS 186-5; TLS certificates, S/MIME, code signing, key transport |
| **Known Attacks & Pitfalls** | Never use textbook RSA (`std.legacy.TextbookRSA` -> `BROKEN`, Hastad/Coppersmith/malleability) or PKCS#1 v1.5 encryption (Bleichenbacher padding oracle -> `W_LEGACY_PRIMITIVE`); small `d` enables Wiener/Boneh-Durfee attacks; `RSA_OAEP` requires a matching `label` on decryption and rejects tampered ciphertexts with `None` |
| **ProofOven Detection** | `oven attack --pillar nt` runs Hastad broadcast, Coppersmith, and Wiener/Boneh-Durfee attacks; `oven check` flags `TextbookRSA` with `W_BROKEN_PRIMITIVE`; `oven bake --quantum` flags standalone RSA with `E_ADEQ_QUANTUM_BROKEN_ASSUMP` |
| **Recommended Replacement** | Prefer `MLKEM` (for KEM) and `Ed25519` / `ML-DSA` (for signatures) in new post-quantum protocols |

#### API & Signatures

**`std.pk.RSA_OAEP` (RFC 8017 §7.1 RSAES-OAEP with SHA-256 / MGF1-SHA256):**
- `RSA_OAEP.keygen(bits?: Nat, allow_insecure_bits?: Bool) -> (pk, sk)` : generates an RSA keypair (`STD-13`). Defaults to `2048` bits and accepts `2048..=4096` bits. Any request with `bits < 2048` fails closed with an error unless `allow_insecure_bits = true` is passed explicitly (which permits toy moduli down to `512` bits for demos/tests; `< 512` and `> 4096` are always rejected)
- `RSA_OAEP.encrypt(pk, msg: Byte[*] | Str, label?: Byte[*] | Str) -> Byte[*]` : randomized OAEP encryption bound to optional `label` (defaults to empty bytes `""`)
- `RSA_OAEP.decrypt(sk, ct: Byte[*], label?: Byte[*] | Str) -> Byte[*] | None` : decrypts and verifies OAEP padding & label hash; returns `None` on invalid padding, tampered ciphertext, or mismatched label

**`std.pk.RSA_PSS` (RFC 8017 §8.1 RSASSA-PSS with SHA-256 / MGF1-SHA256):**
- `RSA_PSS.keygen(bits?: Nat, allow_insecure_bits?: Bool) -> (pk, sk)` : generates an RSA signing keypair using the same `STD-13` bounds (default & minimum `2048` bits, maximum `4096` bits; `< 2048` requires explicit `allow_insecure_bits = true`, minimum `512` bits)
- `RSA_PSS.sign(sk, msg: Byte[*] | Str, salt_len?: Nat) -> Byte[*]` : probabilistic PSS signature (optional `salt_len`, defaults to SHA-256 digest length `32`)
- `RSA_PSS.verify(pk, msg: Byte[*] | Str, sig: Byte[*], salt_len?: Nat) -> Bool` : verifies the PSS signature against `(pk, msg, salt_len?)`

#### Runnable Example (Randomized `RSA_OAEP` + Label Binding & `RSA_PSS` Signatures)

```oven
import std.pk.{RSA_OAEP, RSA_PSS}
import std.text.Utf8

test "RFC 8017 RSA_OAEP encryption/tamper rejection and RSA_PSS signing":
  // 1. RSA-OAEP: randomized ciphertexts & label-authenticated decryption
  (pk, sk) = RSA_OAEP.keygen()
  ct1 = RSA_OAEP.encrypt(pk, "proofoven-oaep-secret", "session:v1")
  ct2 = RSA_OAEP.encrypt(pk, "proofoven-oaep-secret", "session:v1")
  assert(ct1 != ct2)
  pt = RSA_OAEP.decrypt(sk, ct1, "session:v1")
  assert(Utf8.decode(pt) == "proofoven-oaep-secret")
  assert(RSA_OAEP.decrypt(sk, ct1, "wrong-label") == None)

  // 2. RSA-PSS: probabilistic signature generation & tamper rejection
  (spk, ssk) = RSA_PSS.keygen()
  sig = RSA_PSS.sign(ssk, "approve:tx-42")
  assert(RSA_PSS.verify(spk, "approve:tx-42", sig))
  assert(!RSA_PSS.verify(spk, "approve:tx-99", sig))
```

#### Further Reading

- [IETF RFC 8017 — PKCS #1: RSA Cryptography Specifications Version 2.2 (OAEP & PSS)](https://datatracker.ietf.org/doc/html/rfc8017)
- [Dan Boneh — Twenty Years of Attacks on the RSA Cryptosystem (AMS Notices, 1999)](https://crypto.stanford.edu/~dabo/papers/RSA-survey.pdf)
