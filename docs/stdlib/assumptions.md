# Hardness Assumptions (`std.assump`)

ProofOven treats cryptographic hardness assumptions as **typed, first-class mathematical objects** tracked across theorem headers (`assuming ...`), Adequacy Gate 4 (undeclared transitive assumptions & quantum-safety checks), Lean 4 certificates, and `oven estimate` concrete bit-security calculators.

---

## 1. Discrete Logarithm & Diffie-Hellman (`DDH`, `DLOG`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `THEORETICAL (INTERFACE)` *(classical standard; **quantum-broken** by Shor's algorithm)* |
| **Required Assumptions** | Implication chain: `SXDH ==> DDH ==> CDH ==> DLOG` in prime-order group `G` |
| **Concrete Security** | Prime-order EC (`P256`/`Ristretto255`): ~126–128 b classical (`O(sqrt(\|G\|))` Pollard-rho) · **0 b quantum** (Shor) |
| **Standards & Industry Use** | Katz-Lindell §9.3, Boneh-Shoup §10; ECDH, ElGamal, Schnorr, Pedersen, Bulletproofs, PSI/PSI-CA |
| **Known Attacks & Pitfalls** | Composite-order / cofactor groups leak bits via Pohlig-Hellman; `DDH` is **false** in symmetric Type-1 pairing groups (use `DLIN` or Type-3 `SXDH`); Shor breaks all finite-field and EC groups |
| **ProofOven Detection** | `oven bake --quantum` rejects standalone `DDH`/`DLOG` with **`E_ADEQ_QUANTUM_BROKEN_ASSUMP`** unless combined via `DDH \| MLWE`; `oven estimate` applies Pollard-rho bounds |
| **Recommended Replacement** | For post-quantum proofs, replace with `MLWE`/`LWE` or combine via a hybrid combiner (`assuming DDH(G) \| MLWE(...)`) |

#### API & Signatures

- `assuming DDH(G)` · `assuming DLOG(G)` — single classical group assumptions (`G` is a declared `PrimeOrderGroup(lambda)` or curve)
- `assuming DDH(G) | MLWE(3, 256, 3329, 2)` — **hybrid disjunction combiner** (remains secure if *either* classical DDH *or* PQ MLWE holds; accepted by `oven bake --quantum`)
- `Adv(DDH(G))` · `Adv(DLOG(G))` — symbolic advantage terms used in `bound:` and `| loss:` clauses

#### Runnable Examples (Single Assumption vs. Hybrid Post-Quantum Combiner)

```oven
level L2
import std.assump.{DDH, DLOG, MLWE}

// 1. Classical DDH theorem (fails `oven bake --quantum` with E_ADEQ_QUANTUM_BROKEN_ASSUMP)
theorem elgamal_cpa_classical
  assuming DDH(G)
  claim:   ElGamal_CPA ~= Ideal_RandCt
  bound:   Adv(DDH(G))
proof:
  ElGamal_CPA ~> Ideal_RandCt by reduce DDH(G) using Red_ElGamal

// 2. Hybrid classical + PQ KEM theorem (accepted under `oven bake --quantum`)
theorem hybrid_kem_ind_cca
  assuming DDH(G) | MLWE(3, 256, 3329, 2)
  claim:   HybridKEM_Real ~= HybridKEM_Ideal
  bound:   min(Adv(DDH(G)), Adv(MLWE(3, 256, 3329, 2)))
proof:
  HybridKEM_Real ~> HybridKEM_Ideal by reduce (DDH(G) | MLWE(3, 256, 3329, 2)) using Red_Hybrid
```

#### Further Reading

- [Dan Boneh — The Decision Diffie-Hellman Problem (ANTS 1998)](https://crypto.stanford.edu/~dabo/papers/DDH.pdf)
- [Peter W. Shor — Polynomial-Time Algorithms for Prime Factorization and Discrete Logarithms on a Quantum Computer (SIAM J. Comput., 1997)](https://arxiv.org/abs/quant-ph/9508027)
- [Boneh & Shoup — Ch. 10: Discrete Logarithms and Diffie-Hellman](https://toc.cryptobook.us/)

---

## 2. Cryptographic Property Interfaces (`IND_CPA`, `ZK`, `KS`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `THEORETICAL (INTERFACE)` |
| **Required Assumptions** | Abstract security properties satisfied by concrete schemes (`IND_CPA` from `PRF`/`DDH`/`MLWE`; `ZK` / `HVZK` & `KnowledgeSoundness` `KS` from Sigma/Bulletproofs/PLONK) |
| **Concrete Security** | Inherited from the concrete instantiating primitive and tracked via `Adv(...)` terms in `bound:` |
| **Standards & Industry Use** | Katz-Lindell §3/§12, Boneh-Shoup §5/§19; modular protocol composition and simulation proofs |
| **Known Attacks & Pitfalls** | Confusing `IND_CPA` with `IND_CCA2` (malleability attacks); requiring only plain `Soundness` when a simulator invokes `Extract` (requires **`KnowledgeSoundness`** `KS`!) |
| **ProofOven Detection** | Adequacy Gate 3 rejects `Extract` without `requires ZKP.KnowledgeSoundness` via **`E_ADEQ_WEAK_PRIMITIVE`**; Gate 4 rejects undeclared assumptions via **`E_ADEQ_UNDECLARED_ASSUMPTION`** |
| **Recommended Replacement** | Always declare the exact required capability (`IND_CCA2`, `ZKP.KnowledgeSoundness`, `ZKP.HVZK`) in the protocol header |

#### API & Signatures

- `requires Scheme.IND_CPA`, `requires ZKP.HVZK`, `requires ZKP.KnowledgeSoundness` (`KS`)

#### Runnable Example

```oven
// Adequacy Gate 3 enforces KnowledgeSoundness whenever Sim calls Extract
protocol VerifiedReveal(ZKP: SigmaBullets)
  requires ZKP.KnowledgeSoundness, ZKP.HVZK
:
  round 1:
    P: pi <-$ ZKP.prove("reveal/v1", stmt, wit)
    P -> V: pi
    V: verify ZKP.verify("reveal/v1", stmt, pi) else abort("invalid_proof")
```

#### Further Reading

- [Goldwasser & Micali — Probabilistic Encryption (JCSS 1984 — IND-CPA Foundations)](https://www.sciencedirect.com/science/article/pii/0022000084900709)
- [Bellare & Goldreich — On Defining Proofs of Knowledge (CRYPTO 1992)](https://link.springer.com/chapter/10.1007/3-540-48071-4_28)
- [Boneh & Shoup — Ch. 5 & Ch. 19: Chosen-Plaintext Security & Zero-Knowledge](https://toc.cryptobook.us/)

---

## 3. Lattice Post-Quantum Assumptions (`LWE`, `MLWE`, `SIS`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `STANDARDIZED PQC` *(falsifiable worst-case-to-average-case lattice assumptions)* |
| **Required Assumptions** | Regev (2005) `GapSVP/SIVP -> LWE`; Langlois-Stehle (2015) `MLWE`/`MSIS`; Ajtai (1996) `SIVP -> SIS` |
| **Concrete Security** | Calibrated by `proofoven-estimators` (`oven estimate --quantum`) using primal/dual BKZ core-SVP & sieving models (typically 128–256 b classical & quantum) |
| **Standards & Industry Use** | NIST FIPS 203 (`ML-KEM`), NIST FIPS 204 (`ML-DSA`), FrodoKEM, FHE (`BFV`/`BGV`/`CKKS`/`TFHE`), lattice commitments & ABE |
| **Known Attacks & Pitfalls** | Under-parameterized dimension/noise falls to LLL/BKZ (`proofoven-lattice`); avoid non-standard `Evasive LWE` without tracking counterexample caveats |
| **ProofOven Detection** | `oven estimate --quantum --synthesize-params` flags under-sized parameters (`E_COMPLEX_BELOW_TARGET`, `⚠ BURNT (WEAK)`); `oven bake --quantum` accepts `LWE`/`MLWE`/`SIS` cleanly |
| **Recommended Replacement** | Canonical post-quantum hardness assumptions (pair with `CRHF`/`SLH-DSA` if hash-only conservatism is desired) |

#### API & Signatures

- `assuming LWE(n, q, sigma)` — plain LWE (`n`: secret dimension, `q`: modulus, `sigma`: discrete Gaussian noise width)
- `assuming MLWE(k, n, q, eta)` — Module-LWE (`k`: module rank e.g. `2`/`3`/`4`, `n`: ring degree e.g. `256`, `q`: prime modulus e.g. `3329`, `eta`: CBD noise parameter e.g. `2`/`3`)
- `assuming SIS(n, m, q, beta)` — Short Integer Solution (`n`: rows, `m`: samples, `q`: modulus, `beta`: Euclidean norm bound)

#### Runnable Example

```oven
level L2
import std.assump.{MLWE, SIS}

// Concrete MLWE security estimation hook:
//   oven estimate --target-bits 128 --quantum --synthesize-params
fn mlwe_param_sanity(k: Nat, n: Nat, q: Nat) -> Bool:
  (k * n >= 512) and (q == 3329)

test "ML-KEM-768 dimension check":
  assert(mlwe_param_sanity(3, 256, 3329))
```

#### Further Reading

- [Oded Regev — On Lattices, Learning with Errors, Random Linear Codes, and Cryptography (JACM 2009)](https://cims.nyu.edu/~regev/papers/qcrypto.pdf)
- [Miklós Ajtai — Generating Hard Instances of Lattice Problems (STOC 1996 — SIS)](https://dl.acm.org/doi/10.1145/237814.237838)
- [Chris Peikert — A Decade of Lattice Cryptography (ePrint 2015/939)](https://eprint.iacr.org/2015/939)

---

## 4. Frontier Assumption (`iO` — Indistinguishability Obfuscation)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `THEORETICAL (INTERFACE)` |
| **Required Assumptions** | Standalone `iO` assumption, OR **JLS21** reduction from sub-exponential `SXDH` + `LWE` + `LPN(Z_p)` + `PRG_NC0` |
| **Concrete Security** | Asymptotic / theoretical (JLS21 instantiation is **0 b quantum** due to `SXDH`; PQ `iO` remains open/research) |
| **Standards & Industry Use** | Garg et al. (2013), Jain-Lin-Sahai (2021); theoretical foundations for FE, BZ14 traitor tracing, witness encryption, and deniable encryption |
| **Known Attacks & Pitfalls** | Applying `iO` to circuits that differ on even a single input or differ in size invalidates the reduction; conflating `iO` with impossible `VBB` obfuscation |
| **ProofOven Detection** | `oven bake` checks circuit-equivalence & padding preconditions and flags JLS21 under `--quantum` (`E_ADEQ_QUANTUM_BROKEN_ASSUMP`) |
| **Recommended Replacement** | Use standard falsifiable assumptions (`DDH`, `MLWE`, `CRHF`) whenever an `iO`-free construction exists |

#### API & Signatures

- `assuming iO` · `Adv(iO)`

#### Runnable Example

```oven
level L2
import std.assump.iO

theorem io_equiv_demo
  assuming iO
  claim:   Obf(C0) ~= Obf(C1)
  bound:   Adv(iO)
proof:
  Obf(C0) ~> Obf(C1) by reduce iO using Red_CircuitEquiv
```

#### Further Reading

- [Jain, Lin & Sahai — Indistinguishability Obfuscation from Well-Founded Assumptions (STOC 2021 / ePrint 2020/394)](https://eprint.iacr.org/2020/394)
- [Sahai & Waters — How to Use Indistinguishability Obfuscation: Deniable Encryption, and More (STOC 2014 / ePrint 2013/454)](https://eprint.iacr.org/2013/454)
