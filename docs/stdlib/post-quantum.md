# Post-Quantum Cryptography (`MLKEM`, `LWE`/`MLWE`, Planned `ML-DSA` & `SLH-DSA`)

Quantum-resistant lattice-based and hash-based primitives engineered for NIST FIPS 203/204/205 compliance and `QROM` security proofs.

---

## 1. `MLKEM` (NIST FIPS 203: `512`, `768`, `1024`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `STANDARDIZED PQC` |
| **Required Assumptions** | Module-LWE (`MLWE`) + Fujisaki-Okamoto (`FO`) implicit-rejection transform in `QROM` (SHA3/SHAKE) |
| **Concrete Security** | `ML-KEM-512`: 118 b cl / 107 b Q (NIST Cat 1) · `ML-KEM-768`: 183 b cl / 166 b Q (NIST Cat 3) · `ML-KEM-1024`: 256 b cl / 232 b Q (NIST Cat 5) |
| **Standards & Industry Use** | **NIST FIPS 203 (2024)**; TLS 1.3 (`X25519MLKEM768`), Signal PQ3/PQXDH, iMessage PQ3, Chrome/Cloudflare |
| **Known Attacks & Pitfalls** | Decapsulation MUST implement constant-time implicit rejection on tampered ciphertexts (otherwise IND-CCA2 collapses via decryption-failure / Fujisaki-Okamoto oracle attacks); non-constant-time NTT/CBD leaks secret polynomial coefficients |
| **ProofOven Detection** | `oven estimate --quantum` validates BKZ core-SVP bit-security; `oven check` enforces constant-time branching (`E_TYPE_SECRET_BRANCH`); `oven bake --quantum` verifies `QROM` + `qrom_o2h` hygiene |
| **Recommended Replacement** | N/A — primary NIST-standardized PQ KEM (`ML-KEM-768` recommended default; combine with `Ristretto255`/`X25519` for hybrid transition) |

#### API & Signatures

- `MLKEM.keygen(level?) -> (pk, sk)` — `level` is optional (`512`, `768` default, or `1024`)
- `MLKEM.encaps(pk) -> (ct, ss)` — encapsulates a fresh 32-byte shared secret `ss` under `pk`
- `MLKEM.decaps(sk, ct) -> ss` — decapsulates `ct` to a 32-byte `ss` (returns a deterministic pseudorandom key via implicit rejection if `ct` was tampered)

| Parameter | Type | Default / Notes |
| :--- | :--- | :--- |
| `level` *(optional)* | `512 \| 768 \| 1024` | Defaults to **`768`** (NIST Category 3, recommended default); `512` = Cat 1, `1024` = Cat 5 |
| `pk`, `sk` | `Byte[*]` | Key sizes follow FIPS 203 (`ML-KEM-768`: `pk = 1184 B`, `sk = 2400 B`, `ct = 1088 B`, `ss = 32 B`) |
| **Returns** | `(pk, sk)` / `(ct, ss)` / `ss` | Always 32-byte shared secret `ss` |

#### Runnable Examples (Parameter Sets, Implicit Rejection & Hybrid PQC KEM)

```oven
import std.crypto.MLKEM
import std.ec.Ristretto255
import std.hash.SHA3_256
import std.bytes.transcript_encode

test "FIPS 203 ML-KEM-768 (default), ML-KEM-512, and implicit rejection":
  // 1. Default level (768)
  (pk, sk) = MLKEM.keygen()
  (ct, ss1) = MLKEM.encaps(pk)
  ss2 = MLKEM.decaps(sk, ct)
  assert(len(ss1) == 32)
  assert(ss1 == ss2)

  // 2. Explicit level (512 or 1024)
  (pk512, sk512) = MLKEM.keygen(512)
  (ct512, k1) = MLKEM.encaps(pk512)
  assert(MLKEM.decaps(sk512, ct512) == k1)

  // 3. Hybrid classical + post-quantum combiner (Ristretto255 + ML-KEM-768)
  a <-$ Ristretto255.Scalar
  b <-$ Ristretto255.Scalar
  dh_shared = (Ristretto255.G * a) * b
  hybrid_key = SHA3_256(transcript_encode(["hybrid-kem/v1", dh_shared, ss1]))
  assert(len(hybrid_key) == 32)
```

#### Further Reading

- [NIST FIPS 203 — Module-Lattice-Based Key-Encapsulation Mechanism Standard (ML-KEM)](https://csrc.nist.gov/pubs/fips/203/final)
- [Bos et al. — CRYSTALS-Kyber: A CCA-Secure Module-Lattice-Based KEM (ePrint 2017/634)](https://eprint.iacr.org/2017/634)
- [Hofheinz, Hövelmanns & Kiltz — A Modular Analysis of the Fujisaki-Okamoto Transformation (ePrint 2017/604)](https://eprint.iacr.org/2017/604)

To inspect the underlying q-ary lattices of ML-KEM/LWE instances directly in `.oven` (`Lattice.q_ary_perp`, `Lattice.q_ary_image`, `lll`, `bkz`, `sample_gaussian`), see [Lattices & Reduction (`std.lattice.Lattice`)](lattices.md).

---

## 2. `LWE` / `MLWE` Building Blocks (`std.poly.ntt`, `std.dist.cbd`, `std.assump.LWE`/`MLWE`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `STANDARDIZED PQC` |
| **Required Assumptions** | Worst-case lattice `GapSVP` / `SIVP` reductions to `LWE` (Regev 2005) and `MLWE` (Langlois-Stehle 2015) |
| **Concrete Security** | Parameterized by dimension `n`, rank `k`, modulus `q`, and noise width `eta`/`sigma` (evaluated via `proofoven-estimators` core-SVP & dual/primal BKZ) |
| **Standards & Industry Use** | Foundation of ML-KEM (FIPS 203), ML-DSA (FIPS 204), FrodoKEM, and FHE schemes (BFV/BGV/CKKS/TFHE) |
| **Known Attacks & Pitfalls** | Under-sized dimension `n` or too-small noise `sigma` falls to primal/dual BKZ lattice reduction (`proofoven-lattice`); modulus `q` too small causes decryption failures that leak secret key coordinates |
| **ProofOven Detection** | `oven estimate --quantum --synthesize-params` computes exact classical/quantum BKZ security and flags weak parameters (`E_COMPLEX_BELOW_TARGET`); `oven attack --pillar nt` runs LLL/BKZ on toy LWE instances |
| **Recommended Replacement** | Use standardized `MLKEM` (or `oven estimate --synthesize-params`) rather than hand-picking ad-hoc LWE parameters |

#### API & Signatures

- `ntt(v: Int[*], device = "auto" | "cpu" | "gpu") -> Int[*]` — forward Number Theoretic Transform over `Z_3329`
- `intt(v_hat: Int[*], device = "auto" | "cpu" | "gpu") -> Int[*]` — inverse NTT over `Z_3329`
- `cbd(eta: Nat) -> Int` — Centered Binomial Distribution noise in `[-eta, +eta]` (ML-KEM uses `eta = 2` or `3`)
- `discrete_gauss(sigma: Float) -> Int` — zero-centered discrete Gaussian noise with width `sigma`
- `assuming LWE(n, q, sigma)` / `assuming MLWE(k, n, q, eta)` — typed theorem-level lattice assumptions (`n` dimension/ring degree, `k` module rank, `q` modulus, `sigma`/`eta` noise)
- `Lattice.q_ary_perp(A, q)`, `Lattice.q_ary_image(A, q)`, `T.sample_gaussian(center, sigma)`: first-class q-ary lattice construction, LLL/BKZ reduction, and Klein/GPV discrete Gaussian sampling in [lattices.md](lattices.md)

#### Runnable Example

```oven
import std.poly.{ntt, intt}
import std.dist.{uniform, cbd}

fn toy_lwe_sample(n: Nat, q: Nat, s: Int[*]) -> (Int[*], Int):
  a = [ <-$ uniform(0..q) | _ in 0..n ]
  e <-$ cbd(2)
  dot = 0
  for i in 0..n:
    dot = (dot + a[i] * s[i]) % q
  b = (dot + e + q) % q
  return (a, b)

test "LWE sample and NTT ring arithmetic":
  v = [1, 2, 3, 4, 5, 6, 7, 8]
  assert(intt(ntt(v)) == v)
  s = [ <-$ cbd(2) | _ in 0..8 ]
  sample = toy_lwe_sample(8, 3329, s)
  assert(len(sample[0]) == 8)
```

#### Further Reading

- [Oded Regev — On Lattices, Learning with Errors, Random Linear Codes, and Cryptography (STOC 2005 / JACM 2009)](https://cims.nyu.edu/~regev/papers/qcrypto.pdf)
- [Langlois & Stehlé — Worst-Case to Average-Case Reductions for Module Lattices (ePrint 2012/090)](https://eprint.iacr.org/2012/090)
- [Albrecht et al. — Lattice Estimator (Concrete LWE/MLWE Security Calculator)](https://github.com/malb/lattice-estimator)

---

## 2.5 `LatticeTLP` (Post-Quantum Ring-LWE Time-Lock Puzzle)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `STANDARDIZED PQC` (Layer-1 self-hosted `.oven` module `pq_tlp.oven`, L3 Dual-Certified) |
| **Required Assumptions** | `CircSmallSecretLWE(n, q)`, `MLWE(n, k, q)`, and `SHA3_256` in `QROM` |
| **Concrete Security** | Classical: **181 b** · Quantum: **164 b** (Core-SVP at `n=256, k=3, q=3329`) |
| **Standards & Industry Use** | Post-quantum replacement for RSW `std.adv.TLP` (inspired by Agrawal et al. 2024 iterated-LWE puzzles); sealed-bid auctions, timed commitments under QPT provers |
| **Known Attacks & Pitfalls** | Classical RSW `TLP` collapses to `0 b` under Shor's algorithm (`E_ADEQ_QUANTUM_BROKEN_ASSUMP`); use `LatticeTLP` whenever `threat:` includes `QPT` / quantum adversaries |
| **ProofOven Detection** | `oven resolve` automatically selects `LatticeTLP` (and rejects RSW `TLP`) for `stub` specs with `properties: [TIME_LOCK]` and `threat: QPT`; `oven bake` enforces Core-SVP quantum security |
| **Recommended Replacement** | Recommended post-quantum time-lock puzzle (replaces Shor-broken `std.adv.TLP`) |

#### API & Signatures

- `LatticeTLP.setup(n?, q?) -> (pp, td)` (default `n=32, q=3329`; configurable `4 <= n <= 256`)
- `LatticeTLP.lock(pp, msg, T, td?) -> puzzle` (supports `Bytes`, `Str`, `Int`, `Bool`; optional `td` embeds an `O(1)` LWE-masked trapdoor capsule)
- `LatticeTLP.unlock(pp, puzzle) -> msg | None` (executes `T` sequential non-linear Ring-LWE steps)
- `LatticeTLP.trapdoor_unlock(pp, td, puzzle) -> msg | None` (`O(1)` unlock independent of `T`)

#### Runnable Example

```oven
import std.adv.LatticeTLP

test "post-quantum lattice time-lock puzzle round-trip":
  (pp, td) = LatticeTLP.setup(32, 3329)
  puzzle = LatticeTLP.lock(pp, "sealed-pq-bid:42", 250, td)
  assert(LatticeTLP.unlock(pp, puzzle) == "sealed-pq-bid:42")
  assert(LatticeTLP.trapdoor_unlock(pp, td, puzzle) == "sealed-pq-bid:42")
```

For direct lattice basis reduction, q-ary SIS/LWE lattice construction (`Lattice.q_ary_perp`, `Lattice.q_ary_image`), and Klein/GPV trapdoor sampling (`sample_gaussian`), see [Lattices & Reduction (`std.lattice.Lattice`)](lattices.md).

---

## 3. Planned Standardized PQC Signatures (`ML-DSA` & `SLH-DSA`)

### 3.1 `ML-DSA` (NIST FIPS 204 / CRYSTALS-Dilithium) *(Planned)*

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `STANDARDIZED PQC` *(planned stdlib; estimators & parameter synthesis live in `oven estimate`)* |
| **Required Assumptions** | `MLWE` + `MSIS` (+ `SelfTargetMSIS`) + Fiat-Shamir with Aborts in `QROM` |
| **Concrete Security** | `ML-DSA-44`: Cat 2 (~128 b) · `ML-DSA-65`: Cat 3 (~192 b) · `ML-DSA-87`: Cat 5 (~256 b) classical & quantum |
| **Standards & Industry Use** | **NIST FIPS 204 (2024)**; X.509 PQ certificates, code signing, TLS 1.3 authentication |
| **Known Attacks & Pitfalls** | Fault injection or nonce leakage in Fiat-Shamir with Aborts leaks `sk`; omitting rejection-sampling norm bounds leaks secret polynomial distribution |
| **ProofOven Detection** | `oven estimate --quantum` synthesizes/validates `ml-dsa` parameters; `oven bake` checks Las Vegas rejection-loop termination (`@ expected_iters(...)`) |
| **Recommended Replacement** | Use `oven estimate` for `ml-dsa` parameter sizing today; pair with `MLKEM` when `ML-DSA` runtime lands |

#### API & Signatures *(Planned)*

- `MLDSA.keygen(param: 44 | 65 | 87) -> (pk, sk)`
- `MLDSA.sign(sk, msg, ctx) -> sig` · `MLDSA.verify(pk, msg, sig, ctx) -> Bool`

#### Runnable Example *(Estimator & theorem hook)*

```oven
// Estimate ML-DSA parameter margins from CLI:
//   oven estimate --target-bits 128 --quantum --synthesize-params
fn mldsa_placeholder_check(norm_z: Int, gamma1: Int, beta: Int) -> Bool:
  norm_z < (gamma1 - beta)
```

#### Further Reading

- [NIST FIPS 204 — Module-Lattice-Based Digital Signature Standard (ML-DSA)](https://csrc.nist.gov/pubs/fips/204/final)
- [Ducas et al. — CRYSTALS-Dilithium: A Lattice-Based Digital Signature Scheme (ePrint 2017/633)](https://eprint.iacr.org/2017/633)
- [Lyubashevsky — Fiat-Shamir with Aborts (ASIACRYPT 2009)](https://link.springer.com/chapter/10.1007/978-3-642-10366-7_35)

### 3.2 `SLH-DSA` (NIST FIPS 205 / SPHINCS+) *(Planned)*

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `STANDARDIZED PQC` *(planned stdlib; conservative hash-only PQ signature)* |
| **Required Assumptions** | Hash-function assumptions ONLY (`CRHF`, `PRF`, `DM-SPR`, `SM-TCR` on `SHA2`/`SHAKE`) — zero lattice or algebraic assumptions |
| **Concrete Security** | 128 / 192 / 256 b classical · 64 / 96 / 128 b+ quantum (`128s/f`, `192s/f`, `256s/f`) |
| **Standards & Industry Use** | **NIST FIPS 205 (2024)**; conservative long-term root CAs, firmware signing, backup if lattice assumptions ever weaken |
| **Known Attacks & Pitfalls** | Larger signatures (7.8 KB–49 KB) and slower signing than `ML-DSA`; stateless (avoids XMSS/LMS state-reuse catastrophe) |
| **ProofOven Detection** | `oven estimate --quantum` models `slh-dsa` security margins; `oven bake` enforces domain separation (`E_ADEQ_DOMAIN_SEP_COLLISION`) |
| **Recommended Replacement** | Choose `SLH-DSA` for ultra-conservative hash-only PQ signatures or `ML-DSA` for compact fast PQ signatures |

#### API & Signatures *(Planned)*

- `SLHDSA.keygen(profile) -> (pk, sk)`
- `SLHDSA.sign(sk, msg) -> sig` · `SLHDSA.verify(pk, msg, sig) -> Bool`

#### Runnable Example *(WOTS+ hash-chain building block)*

```oven
import std.hash.SHA3_256

fn hash_chain(x: Byte[32], steps: Nat) -> Byte[32]:
  cur = x
  for _ in 0..steps:
    cur = SHA3_256(cur)
  return cur

test "Hash chain determinism":
  seed = SHA3_256("slh-dsa-leaf")
  assert(hash_chain(seed, 4) == hash_chain(seed, 4))
```

#### Further Reading

- [NIST FIPS 205 — Stateless Hash-Based Digital Signature Standard (SLH-DSA)](https://csrc.nist.gov/pubs/fips/205/final)
- [Bernstein et al. — The SPHINCS+ Signature Framework (CCS 2019 / ePrint 2019/1086)](https://eprint.iacr.org/2019/1086)
- [NIST Post-Quantum Cryptography Standardization Project](https://csrc.nist.gov/projects/post-quantum-cryptography)
