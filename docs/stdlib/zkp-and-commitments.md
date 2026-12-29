# Zero-Knowledge Proofs & Commitments (`SigmaBullets`, Pedersen, Fiat-Shamir, `zk_tx`)

Zero-knowledge proof systems, perfectly hiding commitments, non-interactive Fiat-Shamir transforms, and high-level `zk_tx` circuits. See also [04 — Zero-Knowledge Proofs & Contracts](../guide/04-zkp-and-contracts.md).

---

## 1. `SigmaBullets` & `std.crypto.ZKP` (Concrete Ristretto255 Schnorr + Bulletproofs-Style IPA)

Implemented concretely over prime-order `Ristretto255` under `#![forbid(unsafe_code)]` (zero symbolic mocks), providing non-interactive domain-separated Schnorr Sigma proofs, homomorphic Pedersen commitments, and logarithmic-round (`log2(n)` rounds) Bulletproofs-style Inner-Product Argument (IPA) proofs with byte-level tamper rejection.

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(concrete Ristretto255 Schnorr + IPA, `#![forbid(unsafe_code)]`; classical 126–128 b; quantum-broken by Shor)* |
| **Required Assumptions** | `DLOG(G)` + `DDH(G)` + `ROM` (or `AGM + ROM` for tight extraction); transparent setup (no trusted SRS) |
| **Concrete Security** | 126–128 b classical (`Ristretto255` / `P256` / `P384`) · **0 b quantum** (Shor) |
| **Standards & Industry Use** | Bunz et al. (2018) Bulletproofs + Sigma-protocol composition; Monero/Mimblewimble range proofs, confidential transactions, malicious PSI-CA |
| **Known Attacks & Pitfalls** | Claiming plain `Soundness` instead of `KnowledgeSoundness` breaks simulation extraction; omitting domain tags enables cross-session proof replay; omitting statement elements from Fiat-Shamir causes Frozen Heart forgery |
| **ProofOven Detection** | Adequacy Gate 3 enforces `requires ZKP.KnowledgeSoundness` (`E_ADEQ_WEAK_PRIMITIVE`) and unique domain tags (`E_ADEQ_DOMAIN_SEP_COLLISION`); `oven attack --pillar zk` catches Frozen Heart (`E_FS_WEAK_TRANSCRIPT`) and missing `ZKP.verify` (`W_MISSING_ZKP_VFY`) |
| **Recommended Replacement** | Recommended transparent classical ZKP; for post-quantum ZKPs migrate to hash-based `FRI` / STARKs |

#### API & Signatures

- **Schnorr Sigma Proofs (also exposed on `ZKP.*`):**
  - `SigmaBullets.prove(domain_tag: Str, stmt, wit) -> Proof` (and 2-arg `SigmaBullets.prove(stmt, wit)`)
  - `SigmaBullets.verify(domain_tag: Str, stmt, proof: Proof) -> Bool` (and 2-arg `SigmaBullets.verify(stmt, proof)`)
- **Pedersen Commitments & Bulletproofs-Style IPA (also exposed on `ZKP.*`):**
  - `SigmaBullets.pedersen_commit(value: Int, blinding: Int) -> Ristretto255.Point` — additively homomorphic Pedersen commitment `value * G + blinding * H` over `Ristretto255` with nothing-up-my-sleeve `H`
  - `SigmaBullets.prove_ipa(a: Int[*], b: Int[*]) -> IPAProof` — logarithmic-round inner-product argument for power-of-two vectors `a`, `b`; returns map `{n, commitment, L, R, a_final, b_final, inner_product}` with `len(L) == len(R) == log2(n)`
  - `SigmaBullets.verify_ipa(ipa_proof) -> Bool` / `SigmaBullets.verify_ipa(commitment, ipa_proof) -> Bool` — verifies the Fiat-Shamir IPA folding transcript and rejects any tampered `commitment`, `L[i]`, `R[i]`, `a_final`, or `b_final`
- **Special-Soundness Extraction & HVZK Simulation (`STD-05`, gated by `KnowledgeSoundness` & `HVZK`):**
  - `ZKP.extract(stmt, proof1, proof2) -> Int` (and 4-arg `ZKP.extract(tag, stmt, proof1, proof2) -> Int`) : real 2-transcript Schnorr rewinding extractor over `Ristretto255`. Verifies that `proof1` and `proof2` share the exact same commitment `R` and use distinct challenges `c1 != c2`, then recovers the witness `x = (z1 - z2) * (c1 - c2)^-1 mod l`. Accepts shorthand `{ "R", "c", "z" }` transcripts (with `stmt = pk`) or canonical `ZKProof` maps; rejects single-argument calls, mismatched commitments, or equal challenges with an error
  - `ZKP.sim_prove(stmt, pk) -> SimulatedProof` (and 3-arg `ZKP.sim_prove(tag, stmt, pk) -> SimulatedProof`) : witness-free Honest-Verifier Zero-Knowledge (HVZK) simulator taking only `stmt` and the `Ristretto255` public key `pk` (never a secret witness). Samples uniform `(c, z)` and sets `R = z * G - c * pk` so `z * G == R + c * pk` holds identically, marks `simulated: true`, and is rejected by sound Fiat-Shamir `ZKP.verify` unless the Random Oracle is programmed

| Parameter | Type | Notes |
| :--- | :--- | :--- |
| `domain_tag` | `Str` | Unique hierarchical context tag (e.g., `"psica/client_r"`). Reusing one tag across distinct proofs triggers `E_ADEQ_DOMAIN_SEP_COLLISION` |
| `stmt` | Any public tuple/value | Public statement bound into the proof transcript; **must** match between `prove` and `verify` |
| `wit` | Any private tuple/value | Secret witness known only to the prover |
| `a`, `b` | `Int[*]` (equal power-of-two length) | Witness vectors for logarithmic-round Bulletproofs-style IPA (`prove_ipa`) |

#### Runnable Examples (Pedersen, Schnorr Sigma, & 8-Element Bulletproofs-Style IPA)

```oven
import std.ec.Ristretto255

test "SigmaBullets concrete Ristretto255 Pedersen, Schnorr, and 8-element IPA":
  // 1. Homomorphic Pedersen commitments on Ristretto255
  c1  = SigmaBullets.pedersen_commit(17, 1001)
  c2  = SigmaBullets.pedersen_commit(25, 2002)
  c12 = SigmaBullets.pedersen_commit(42, 3003)
  assert(Ristretto255.is_on_curve(c1) and (c1 + c2 == c12))

  // 2. Domain-separated Ristretto255 Schnorr Sigma proof
  pi = SigmaBullets.prove("demo/sigma_bullets", (42, 1337), 99)
  assert(SigmaBullets.verify("demo/sigma_bullets", (42, 1337), pi))
  assert(!SigmaBullets.verify("demo/other_context", (42, 1337), pi))
  assert(!SigmaBullets.verify("demo/sigma_bullets", (42, 9999), pi))

  // 3. Logarithmic-round 8-element Inner-Product Argument (log2(8) = 3 rounds)
  a = [1, 2, 3, 4, 5, 6, 7, 8]
  b = [8, 7, 6, 5, 4, 3, 2, 1]
  ipa = SigmaBullets.prove_ipa(a, b)
  assert(ipa.n == 8 and len(ipa.L) == 3 and len(ipa.R) == 3 and ipa.inner_product == 120)
  assert(SigmaBullets.verify_ipa(ipa))
  assert(SigmaBullets.verify_ipa(ipa.commitment, ipa))
```

#### Further Reading

- [Bünz et al. — Bulletproofs: Short Proofs for Confidential Transactions and More (IEEE S&P 2018 / ePrint 2017/1066)](https://eprint.iacr.org/2017/1066)
- [Ivan Damgård — On Sigma-Protocols (Lecture Notes)](https://www.cs.au.dk/~ivan/Sigma.pdf)

---

## 2. Pedersen Commitments

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(Information-Theoretic Hiding `eps = 0`; Computational Binding 126–128 b classical / 0 b quantum)* |
| **Required Assumptions** | Hiding: Information-Theoretic (`IT`, `eps = 0`) · Binding: `DLOG(G)` (requires unknown `log_g(h)` via hash-to-curve!) |
| **Concrete Security** | Infinite hiding (classical & quantum) · 126–128 b classical binding / **0 b quantum** binding (Shor breaks DLOG -> equivocation) |
| **Standards & Industry Use** | Pedersen (1991), Katz-Lindell §6.6; Confidential Transactions, Bulletproofs IPA, Feldman/Pedersen VSS, Zcash |
| **Known Attacks & Pitfalls** | If generator `h` is chosen with a known discrete log `h = g^k`, anyone knowing `k` can open `C = g^m * h^r` to **any** message `m'` (binding completely broken); reusing randomness `r` leaks `m1 - m2` |
| **ProofOven Detection** | `oven bake` requires independent nothing-up-my-sleeve generator derivation `h = hash_to_curve("pedersen/h")`; `oven attack --pillar proto` flags blinding reuse (`E_NONCE_REUSE`) |
| **Recommended Replacement** | Standard homomorphic commitment classically; use `SHA3_256`/`BLAKE3` or Ajtai `SIS` commitments for post-quantum binding |

#### API & Signatures

- `commit(m, r) = G * m + H * r` over `Ristretto255` or `P256` (additively homomorphic: `C1 + C2 = commit(m1 + m2, r1 + r2)`)

#### Runnable Example

```oven
import std.ec.Ristretto255

fn pedersen_commit(H_gen: Ristretto255.Point, m: Int, r: Int) -> Ristretto255.Point:
  (Ristretto255.G * m) + (H_gen * r)

test "Pedersen additive homomorphism":
  H_gen = Ristretto255.G * 7
  c1 = pedersen_commit(H_gen, 10, 3)
  c2 = pedersen_commit(H_gen, 25, 4)
  assert((c1 + c2) == pedersen_commit(H_gen, 35, 7))
```

#### Further Reading

- [Torben P. Pedersen — Non-Interactive and Information-Theoretic Secure Verifiable Secret Sharing (CRYPTO 1991)](https://link.springer.com/chapter/10.1007/3-540-46766-1_9)
- [Boneh & Shoup — Ch. 19–20: Commitments & Zero-Knowledge](https://toc.cryptobook.us/)

---

## 3. Fiat-Shamir Transform

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(when full public transcript + domain tag are hashed; watch Forking Lemma tightness & ROS concurrency)* |
| **Required Assumptions** | Public-coin `Sigma`-protocol (`SpecialSoundness`, `HVZK`) + `ROM` (or `QROM` for PQ Fiat-Shamir with Aborts) |
| **Concrete Security** | Forking Lemma introduces non-tight `sqrt(q_H * eps)` loss in `ROM` (tight in `AGM + ROM`); `oven estimate` computes concrete adjusted bit-security |
| **Standards & Industry Use** | Fiat-Shamir (1986), Pointcheval-Stern (2000), BIP-340 Schnorr, RFC 8032 Ed25519, NIST FIPS 204 ML-DSA, PLONK/STARKs |
| **Known Attacks & Pitfalls** | **Frozen Heart**: omitting `pk`, CRS, public inputs, or any prover commitment from `H(...)` enables trivial forgery without the witness; running interactive 3-move Schnorr concurrently invites ROS attacks (`E_PROTO_CONCURRENT_ROS`) |
| **ProofOven Detection** | `oven attack --pillar zk` / `proto` catches Frozen Heart (**`E_FS_WEAK_TRANSCRIPT`**); `--pillar ros` catches concurrent linear transcripts (**`E_PROTO_CONCURRENT_ROS`**); `oven estimate` flags non-tight security drops (`⚠ BURNT (WEAK)`) |
| **Recommended Replacement** | Always hash canonical length-prefixed `transcript_encode("domain", [crs, stmt, comm])` with `SHA256`/`SHA3_256`/`BLAKE3` |

#### API & Signatures

- `c = SHA256(transcript_encode(["protocol/fs", pk, stmt, comm]))` — pass **one list** containing the unique domain tag followed by **every** public parameter and prover commitment

#### Runnable Example (Domain-Separated vs. Weak Fiat-Shamir)

```oven
import std.bytes.transcript_encode
import std.hash.SHA256

fn fs_challenge(domain: Str, pk: Byte[*], comm: Byte[*]) -> Byte[32]:
  // Always bind domain tag, public key/statement, AND first-round commitment
  SHA256(transcript_encode([domain, pk, comm]))

test "Canonical Fiat-Shamir challenge binding":
  c1 = fs_challenge("schnorr/v1", hex"0102", hex"aabb")
  c2 = fs_challenge("schnorr/v1", hex"0103", hex"aabb")
  c3 = fs_challenge("schnorr/v2", hex"0102", hex"aabb")
  assert(c1 != c2 and c1 != c3)
```

#### Further Reading

- [Fiat & Shamir — How To Prove Yourself: Practical Solutions to Identification and Signature Problems (CRYPTO 1986)](https://link.springer.com/chapter/10.1007/3-540-47721-7_12)
- [Pointcheval & Stern — Security Arguments for Digital Signatures and Blind Signatures (J. Cryptology, 2000)](https://link.springer.com/article/10.1007/s001450010003)
- [Trail of Bits — Coordinated Disclosure of Frozen Heart Vulnerabilities (Bulletproofs & PLONK)](https://blog.trailofbits.com/2022/04/13/part-1-coordinated-disclosure-of-vulnerabilities-affecting-girault-bulletproofs-and-plonk/)

---

## 4. Shielded Contracts & Circuits (`zk_tx` / `@circuit`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(soundness depends on complete witness constraints + range checks + proving backend)* |
| **Required Assumptions** | Inherited from proving backend (`PLONK` KZG: `q-SDH + AGM + ROM`; `FRI`/STARK: `CRHF + ROM/QROM`) + `Poseidon2` |
| **Concrete Security** | 128 b classical (PLONK/Groth16 over BN254/BLS12-381) · 0 b Q for pairing SNARKs; 128 b PQ for hash-based `FRI` |
| **Standards & Industry Use** | Zcash Orchard/Sapling, Tornado/Privacy Pools, zkEVMs, Aztec/Noir-style private state transitions |
| **Known Attacks & Pitfalls** | **Under-constrained witnesses** (`E_ZK_UNCONSTRAINED_WITNESS`), **under-determined systems** (`E_ZK_UNDERDETERMINED_SYSTEM`), **missing range checks** causing finite-field wrap-around inflation (`W_ZK_MISSING_RANGE_CHECK`), and **unbound public inputs** allowing front-running (`W_ZK_UNBOUND_PUBLIC`) |
| **ProofOven Detection** | `oven attack --pillar zk` runs `UnderConstrainedCircuitDetector` and synthesizes concrete dual-witness counterexamples (`🔥 BURNT`) |
| **Execution model** | Runtime evaluator executes `require:` Bool predicates and persists `state:` across calls in a session; R1CS/PLONKish circuit lowering and a standalone prover/verifier binary are not yet implemented |
| **Recommended Replacement** | Always audit every `zk_tx` with `oven attack --pillar zk` and bind all private & public inputs with explicit range bounds |

#### API & Signatures

- `zk_tx Name(public_params...) private: (witnesses...) [state: ...] require: <constraints>`

#### Runnable Example

```oven
zk_tx SafeBalanceTransfer(old_comm: Field, new_comm: Field, recipient: Field)
  private: (sk: Field, balance: Field, amount: Field)
  require:
    old_comm == Poseidon2(sk, balance)
    new_comm == Poseidon2(balance - amount, recipient)
    amount >= 0 and amount <= balance
    balance >= 0 and balance < 1000000
```

#### Further Reading

- [Gabizon, Williamson & Ciobotaru — PLONK: Permutations over Lagrange-bases for Oecumenical Noninteractive Arguments of Knowledge (ePrint 2019/953)](https://eprint.iacr.org/2019/953)
- [Picus — Automated Verification of Determinism / Under-Constrained ZK Circuits (PLDI 2023)](https://github.com/Veridise/Picus)
- [zksecurity/zkbugs — Catalog of Real-World Zero-Knowledge Circuit Vulnerabilities](https://github.com/zksecurity/zkbugs)
