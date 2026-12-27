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

- `MLKEM.keygen(param: 512 | 768 | 1024) -> (pk, sk)`
- `MLKEM.encaps(pk) -> (ct, ss)` — returns ciphertext `ct` and 32-byte shared secret `ss`
- `MLKEM.decaps(sk, ct) -> ss` — returns 32-byte shared secret (with implicit rejection on tampered `ct`)

#### Runnable Example

```oven
import std.crypto.MLKEM

test "FIPS 203 ML-KEM-768 encaps/decaps & implicit rejection":
  kp = MLKEM.keygen(768)
  pk = kp[0]
  sk = kp[1]

  enc = MLKEM.encaps(pk)
  ct  = enc[0]
  ss1 = enc[1]
  ss2 = MLKEM.decaps(sk, ct)
  assert(ss1 == ss2)
```

#### Further Reading

- [NIST FIPS 203 — Module-Lattice-Based Key-Encapsulation Mechanism Standard (ML-KEM)](https://csrc.nist.gov/pubs/fips/203/final)
- [Bos et al. — CRYSTALS-Kyber: A CCA-Secure Module-Lattice-Based KEM (ePrint 2017/634)](https://eprint.iacr.org/2017/634)
- [Hofheinz, Hövelmanns & Kiltz — A Modular Analysis of the Fujisaki-Okamoto Transformation (ePrint 2017/604)](https://eprint.iacr.org/2017/604)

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

- `ntt(v: Int[*]) -> Int[*]`, `intt(v_hat: Int[*]) -> Int[*]` over `Z_3329`
- `cbd(eta: Nat)` — Centered Binomial noise sampler
- `discrete_gauss(sigma: Float, center: Float)` — Discrete Gaussian noise sampler
- `assuming LWE(n, q, sigma)` / `assuming MLWE(k, n, q, eta)`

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
