# MPC, 2PC & Garbling (`Shamir`, `OT`, `PSI`, `PSI-CA`, `PSI-SUM`, Garbled Circuits)

Threshold secret sharing, Oblivious Transfer, Private Set Intersection protocols (PSI, PSI-CA, PSI-SUM), and Yao's Garbled Circuits.

---

## 1. `Shamir` Secret Sharing (`std.crypto.Shamir`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(Information-Theoretic privacy `eps = 0`)* |
| **Required Assumptions** | None — Information-Theoretic (`IT`, unbounded adversary holding `<= t - 1` shares learns zero bits) |
| **Concrete Security** | Infinite classical & quantum confidentiality (`eps = 0`) against `< t` corrupted parties |
| **Standards & Industry Use** | Shamir (1979), Katz-Lindell §14; threshold custody wallets, HSM key backups, BGW MPC, FROST DKG |
| **Known Attacks & Pitfalls** | Plain Shamir is **not verifiable** against malicious dealers or corrupted share-holders (add Feldman/Pedersen VSS for malicious security); small field modulus `p <= n` fails interpolation; reusing randomness across distinct secrets correlates shares |
| **ProofOven Detection** | `oven bake --level L3` proves exact `eps = 0` IT security in Lean 4; `oven attack --pillar proto` flags malicious-share corruption when VSS is omitted |
| **Recommended Replacement** | Use `Shamir` directly for passive/honest-dealer secret sharing; pair with Pedersen commitments (`VSS`) for malicious security |

#### API & Signatures

- `Shamir.split(secret: Int, t: Nat, n: Nat, p?: Int) -> (Int, Int)[*]`
- `Shamir.reconstruct(shares: (Int, Int)[*], p?: Int) -> Int`

| Parameter | Type | Default / Constraints |
| :--- | :--- | :--- |
| `secret` | `Int` | Secret integer reduced modulo `p` (must satisfy `0 <= secret < p`) |
| `t` | `Nat` | Reconstruction threshold (`1 <= t <= n`); any `t` shares recover `secret`, `< t` shares reveal zero bits |
| `n` | `Nat` | Total number of shares generated (`x = 1, 2, ..., n`) |
| `p` *(optional)* | `Int` | Prime field modulus; defaults to ProofOven's 256-bit field prime. If supplied to `split`, pass the **same `p`** to `reconstruct` |
| `shares` | `(Int, Int)[*]` | List of at least `t` `(x, y)` share tuples in any order |

#### Runnable Examples (Default 256-Bit Prime & Explicit Small Prime Field)

```oven
import std.crypto.Shamir

test "Shamir (3-of-5) default prime and custom prime modulus":
  // 1. Default 256-bit prime field — any 3 distinct shares reconstruct 42
  shares = Shamir.split(42, 3, 5)
  assert(len(shares) == 5)
  assert(Shamir.reconstruct(shares[0..3]) == 42)
  assert(Shamir.reconstruct([shares[0], shares[2], shares[4]]) == 42)
  assert(Shamir.reconstruct([shares[4], shares[1], shares[3]]) == 42)

  // 2. Explicit prime modulus p = 65537 (pass p to both split and reconstruct)
  p = 65537
  s_mod = Shamir.split(12345, 2, 4, p)
  assert(Shamir.reconstruct([s_mod[1], s_mod[3]], p) == 12345)
```

#### Further Reading

- [Adi Shamir — How to Share a Secret (Communications of the ACM, 1979)](https://dl.acm.org/doi/10.1145/359168.359176)
- [Feldman — A Practical Scheme for Non-interactive Verifiable Secret Sharing (FOCS 1987)](https://ieeexplore.ieee.org/document/4568297)

---

## 2. 1-out-of-2 Oblivious Transfer (`OT` / `F_OT`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(instantiation-dependent: classical 128 b via DDH+ROM, or post-quantum via MLWE/Kyber-OT)* |
| **Required Assumptions** | `DDH(G)` + `ROM` (Chou-Orlandi / Naor-Pinkas) or `MLWE` (PQ-OT) + `LPN` (Silent OT extension) |
| **Concrete Security** | 128 b classical (over `Ristretto255`/`P256`) · **0 b quantum** for DH-OT; 128 b+ quantum for `MLWE`-OT |
| **Standards & Industry Use** | Naor-Pinkas (2001), Chou-Orlandi (2015), IKNP (2003), Silent OT; core building block of GMW, Yao 2PC, VOLE-PSI, SPDZ |
| **Known Attacks & Pitfalls** | Omitting sender-key domain separation or receiver point validation breaks malicious UC extractability; reusing sender ephemeral secret `a` across sessions leaks receiver choice bit |
| **ProofOven Detection** | `oven bake` checks simulator isolation (Gate 4) and `E_ADEQ_QUANTUM_BROKEN_ASSUMP` under `--quantum`; `oven attack --pillar proto` flags key/nonce reuse (`E_NONCE_REUSE`) |
| **Recommended Replacement** | Use Chou-Orlandi / Simplest OT over `Ristretto255` classically, or `MLWE`-based OT for post-quantum 2PC |

#### API & Signatures

- Ideal functionality `F_OT`: `Sender` inputs `(m0, m1)`, `Receiver` inputs `b: Bool`, `Receiver` receives `m_b`

#### Runnable Example

```oven
functionality F_OT:
  parties: S, R
  state:   msg0 = 0, msg1 = 0

  on input(S, Msgs(m0, m1)):
    msg0 = m0
    msg1 = m1

  on input(R, Choice(b)):
    deliver(R, if b then msg1 else msg0)
```

#### Further Reading

- [Chou & Orlandi — The Simplest Protocol for Oblivious Transfer (LATINCRYPT 2015 / ePrint 2015/267)](https://eprint.iacr.org/2015/267)
- [Ishai, Kilian, Nissim & Petrank — Extending Oblivious Transfers Efficiently (IKNP, CRYPTO 2003)](https://link.springer.com/chapter/10.1007/978-3-540-45146-4_9)
- [Evans, Kolesnikov & Rosulek — A Pragmatic Introduction to Secure Multi-Party Computation](https://securecomputation.org/)

---

## 3. Private Set Intersection (`PSI`, `PSI-CA`, `PSI-SUM`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(classical 128 b via DDH+ROM; malicious variants require ZKP with `KnowledgeSoundness`)* |
| **Required Assumptions** | Semi-honest ECDH-PSI / PSI-CA: `DDH(G)` + `ROM` · PSI-SUM: `DDH(G)` + `ROM` + additive homomorphic ElGamal/Paillier · Malicious multi-round PSI-CA: `+ DLOG(G)` + `ZKP.KnowledgeSoundness` |
| **Concrete Security** | 126–128 b classical (`Ristretto255`/`P256`/`P384`) · **0 b quantum** (Shor) |
| **Standards & Industry Use** | Meadows (1986), De Cristofaro et al. (2012), Ion et al. (Google Private Join and Compute / PSI-SUM), Rindal-Schoppmann (VOLE-PSI) |
| **Known Attacks & Pitfalls** | Omitting `shuffle(...)` on blinded server tags leaks element ordering (breaking PSI-CA into full PSI!); collapsing stateful multi-round PSI-CA into a single-round IND game misses cross-round replay and adaptive state manipulation; plain `Soundness` fails malicious extraction |
| **ProofOven Detection** | Adequacy Gates 1–6 (`E_ADEQ_STATEFUL_COLLAPSE`, `E_ADEQ_PROTOCOL_IDENTITY_MISMATCH`, `E_ADEQ_WEAK_PRIMITIVE`); `oven attack --pillar proto` catches replay (`E_PROTO_REPLAY_FOUND`) and missing `zkpVfy` (`W_MISSING_ZKP_VFY`) |
| **Recommended Replacement** | Use `ECDH-PSI` / `DH-PSI-CA` / `PSI-SUM` over `Ristretto255` for classical settings; use VOLE-PSI (`LPN`) for large sets and PQ security |

#### API & Signatures

- `F_PSI`: delivers `X inter Y` (leaks `(|X|, |Y|)`)
- `F_PSI_CA`: delivers `|X inter Y|` only (leaks `(|X|, |Y|)`)
- `F_PSI_SUM`: delivers `(|X inter Y|, sum_{y in X inter Y} v_y)` (leaks `(|X|, |Y|)`)

#### Runnable Example

```oven
functionality F_PSI_SUM:
  parties: C, S
  state:   server_map = {}
  leakage: sizes: (Nat, Nat)

  on input(S, ServerPairs(Y_map)):
    server_map = Y_map

  on input(C, ClientSet(X)):
    common = X inter keys(server_map)
    total  = sum([ server_map[y] | y in common ])
    leak(sizes = (|keys(server_map)|, |X|))
    deliver(C, (|common|, total))
```

#### Further Reading

- [De Cristofaro, Gasti & Tsudik — Fast and Private Computation of Cardinality of Set Intersection and Union (CANS 2012 / ePrint 2012/210)](https://eprint.iacr.org/2012/210)
- [Ion et al. — On Deploying Secure Computing: Private Intersection-Sum-with-Cardinality (EuroS&P 2020 / ePrint 2019/723)](https://eprint.iacr.org/2019/723)
- [Rindal & Schoppmann — VOLE-PSI: Fast OPRF and Circuit-PSI from Vector-OLE (EUROCRYPT 2021 / ePrint 2021/266)](https://eprint.iacr.org/2021/266)

---

## 4. Garbled Circuits (Yao / Free-XOR / Half-Gates)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `SECURE` *(2PC constant-round; classical 128 b / 64 b quantum with 128-bit wire labels)* |
| **Required Assumptions** | Standard Yao: `PRF`/`PRG` · Free-XOR / Half-Gates: Circular Correlation Robustness (`TCCR`) on fixed-key AES |
| **Concrete Security** | 128 b classical · 64 b quantum (Grover on 128-bit labels; use 256-bit labels for 128 b PQ) |
| **Standards & Industry Use** | Yao (1986), Zahur-Rosulek-Evans (2015) Half-Gates; EMP-toolkit, ABY, hybrid PPML non-linear layers (ReLU/comparison) |
| **Known Attacks & Pitfalls** | Reusing a garbled circuit across two distinct inputs leaks both wire labels (`delta = L0 xor L1`), breaking Free-XOR completely; semi-honest Yao fails against a malicious garbler without cut-and-choose or authenticated garbling (WRK) |
| **ProofOven Detection** | `oven attack --pillar proto` flags garbled-circuit label/offset reuse (`E_NONCE_REUSE`); `oven bake` enforces declared `TCCR` assumption (Gate 4 `E_ADEQ_UNDECLARED_ASSUMPTION`) |
| **Recommended Replacement** | Use Half-Gates + Silent OT for semi-honest 2PC, or Authenticated Garbling (WRK) for malicious 2PC |

#### API & Signatures

- `Garble(circuit, delta) -> (garbled_tables, input_labels, decode_info)`
- `EvalGC(garbled_tables, active_labels) -> output_labels`

#### Runnable Example

```oven

fn free_xor_gate(a: Byte[32], b: Byte[32]) -> Byte[32]:
  a xor b

fn garble_and_row(la: Byte[32], lb: Byte[32], lc: Byte[32], gate_id: Str) -> Byte[32]:
  pad = BLAKE3(gate_id)
  (la xor lb) xor (lc xor pad)

test "Free-XOR linearity sanity":
  delta = BLAKE3("global_delta")
  a0 = BLAKE3("wire_a0")
  b0 = BLAKE3("wire_b0")
  a1 = a0 xor delta
  b1 = b0 xor delta
  assert(free_xor_gate(a1, b1) == free_xor_gate(a0, b0))
```

#### Further Reading

- [Zahur, Rosulek & Evans — Two Halves Make a Whole: Reducing Data Transfer in Garbled Circuits Using Half Gates (EUROCRYPT 2015 / ePrint 2014/756)](https://eprint.iacr.org/2014/756)
- [Bellare, Hoang & Rogaway — Foundations of Garbled Circuits (CCS 2012 / ePrint 2012/265)](https://eprint.iacr.org/2012/265)
- [Wang, Ranellucci & Katz — Authenticated Garbling and Efficient Maliciously Secure Two-Party Computation (CCS 2017 / ePrint 2017/030)](https://eprint.iacr.org/2017/030)
