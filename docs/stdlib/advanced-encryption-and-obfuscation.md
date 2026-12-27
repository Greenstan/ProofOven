# Advanced Encryption & Obfuscation (Traitor Tracing, Broadcast Enc, ABE, FE, `iO`)

Frontier and research-grade cryptographic interfaces modeled in ProofOven for formal security proofs, reduction checking, and architectural prototyping.

---

## 1. Traitor Tracing (`BSW06`, `PLBE`, `BZ14`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `THEORETICAL (INTERFACE)` |
| **Required Assumptions** | `BSW06` (Boneh-Sahai-Waters 2006): Pairing `DLIN` / `3-Party DDH` + `PLBE` (Private Linear Broadcast Encryption) · `BZ14` (Boneh-Zhandry 2014): `iO` + `OWF` (collusion-resistant, optimal ciphertext size) · Lattice TT (GKW18): `LWE` |
| **Concrete Security** | `BSW06`/`PLBE`: 128 b classical (`O(sqrt(N))` ciphertext size over Type-III pairings) / **0 b quantum** · `BZ14`: depends on underlying `iO` instantiation · Lattice TT: 128 b PQ (large parameters) |
| **Standards & Industry Use** | Academic & DRM broadcast forensics (AACS / pay-TV piracy tracing), black-box pirate-decoder tracing (`Trace^{D}(tk)`) |
| **Known Attacks & Pitfalls** | Non-collusion-resistant schemes fail against `t + 1` colluding pirates; non-public-traceability schemes allow dishonest tracers to frame innocent users unless asymmetric tracing is used; `BSW06` `O(sqrt(N))` ciphertexts do not scale to billions without `BZ14`/lattice succinct constructions |
| **ProofOven Detection** | `oven bake` checks `Trace` soundness (no innocent framing), pirate-decoder black-box extraction, and declared assumptions (`E_ADEQ_UNDECLARED_ASSUMPTION`, `E_ADEQ_QUANTUM_BROKEN_ASSUMP`) |
| **Recommended Replacement** | Use `BSW06`/`PLBE` for pairing-based collusion-resistant tracing proofs, `BZ14` for `iO`-based succinct proofs, or `LWE`-based traitor tracing for PQ studies |

#### API & Signatures

- `TraitorTracing.setup(num_users: Nat) -> (pk, msk, tk)`
- `TraitorTracing.keygen(msk, user_id: Nat) -> sk_id`
- `TraitorTracing.encrypt(pk, msg) -> ct` *(and `PLBE.encrypt_index(pk, idx, msg)` for tracing probes)*
- `TraitorTracing.decrypt(sk_id, ct) -> msg`
- `TraitorTracing.trace(tk, oracle_D, eps) -> Set(Nat)` — identifies at least one colluding traitor index `i in S`

#### Runnable Example

```oven
level L2
import std.assump.{DDH, iO}

// Abstract PLBE / BSW06 index-hiding tracing step
fn plbe_probe_delta(p_curr: Real, p_next: Real, eps: Real, n_users: Nat) -> Bool:
  // If decoder advantage jumps by >= eps / n_users at index i, user i is implicated
  (p_curr - p_next) >= (eps / n_users)

test "PLBE tracing jump threshold":
  assert(plbe_probe_delta(0.80, 0.20, 0.50, 4))
  assert(not plbe_probe_delta(0.51, 0.50, 0.50, 4))
```

#### Further Reading

- [Boneh, Sahai & Waters — Fully Collusion Resistant Traitor Tracing with Short Ciphertexts and Private Keys (EUROCRYPT 2006 / ePrint 2006/045)](https://eprint.iacr.org/2006/045)
- [Boneh & Zhandry — Multiparty Key Exchange, Efficient Traitor Tracing, and More from Indistinguishability Obfuscation (CRYPTO 2014 / ePrint 2013/595)](https://eprint.iacr.org/2013/595)
- [Goyal, Koppula & Waters — Collusion Resistant Traitor Tracing from Learning with Errors (STOC 2018 / ePrint 2018/143)](https://eprint.iacr.org/2018/143)

---

## 2. Broadcast Encryption (`BroadcastEnc`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `THEORETICAL (INTERFACE)` |
| **Required Assumptions** | Pairing `q-BDHE` (BGW05 constant-size ciphertext) or `LWE` (PQ broadcast encryption) or subset-cover `PRF` (NNL01) |
| **Concrete Security** | 128 b classical (BGW05 over `BLS12_381`) / **0 b quantum** · 128 b PQ for `LWE` or symmetric subset-cover NNL01 |
| **Standards & Industry Use** | Boneh-Gentry-Waters (2005), Naor-Naor-Lotspiech (2001) subset-difference (Blu-ray AACS), encrypted group messaging |
| **Known Attacks & Pitfalls** | Collusion of revoked users `U - S` must learn nothing about `m`; static vs. adaptive corruption gaps in `q-BDHE` proofs |
| **ProofOven Detection** | `oven bake` enforces collusion-resistance game (revoked set `R` holds all keys `sk_i` for `i in R`) and `E_ADEQ_QUANTUM_BROKEN_ASSUMP` for pairing variants |
| **Recommended Replacement** | For practical dynamic group encryption, use MLS (RFC 9420 TreeKEM) with `MLKEM` + `ChaCha20` |

#### API & Signatures

- `BroadcastEnc.setup(n: Nat) -> (pk, msk)`
- `BroadcastEnc.encrypt(pk, recipient_set: Set(Nat), msg) -> (hdr, ct)`
- `BroadcastEnc.decrypt(pk, recipient_set: Set(Nat), user_id: Nat, sk_id, hdr, ct) -> Option(msg)`

#### Runnable Example

```oven
functionality F_BroadcastEnc:
  parties: Sender, Users
  state:   revoked = empty_set

  on input(Sender, Broadcast(S, msg)):
    deliver(Users, (S, msg))
```

#### Further Reading

- [Boneh, Gentry & Waters — Collusion Resistant Broadcast Encryption with Short Ciphertexts and Private Keys (CRYPTO 2005 / ePrint 2005/018)](https://eprint.iacr.org/2005/018)
- [Naor, Naor & Lotspiech — Revocation and Tracing Schemes for Stateless Receivers (CRYPTO 2001)](https://link.springer.com/chapter/10.1007/3-540-44647-8_3)
- [IETF RFC 9420 — The Messaging Layer Security (MLS) Protocol](https://datatracker.ietf.org/doc/html/rfc9420)

---

## 3. Attribute-Based Encryption (`ABE`: `CP-ABE` & `KP-ABE`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `THEORETICAL (INTERFACE)` |
| **Required Assumptions** | Pairing `SXDH` / `DLIN` / `q-BDHE` (Waters/BSW07) or `LWE` (BGG+14 PQ-ABE) |
| **Concrete Security** | 128 b classical (pairing `BLS12_381`) / **0 b quantum** · 128 b PQ for `LWE`-based ABE |
| **Standards & Industry Use** | Goyal et al. (2006 `KP-ABE`), Bethencourt-Sahai-Waters (2007 `CP-ABE`), ETSI TS 103 458; fine-grained cloud access control |
| **Known Attacks & Pitfalls** | Collusion attacks combining two users' attributes (`{A}` + `{B}` trying to satisfy `A and B`) break naive schemes without per-user key randomization; selective vs. adaptive policy security gaps |
| **ProofOven Detection** | `oven bake` enforces collusion queries in the ABE IND-CPA game and checks declared `SXDH`/`LWE` assumptions |
| **Recommended Replacement** | Use `CP-ABE` / `KP-ABE` for policy-based cryptographic access control; use standard KEM + ACLs where key-escrow authority is already online |

#### API & Signatures

- `CP_ABE.setup() -> (mpk, msk)`
- `CP_ABE.keygen(msk, attrs: Set(Str)) -> sk_attrs`
- `CP_ABE.encrypt(mpk, policy_expr, msg) -> ct`
- `CP_ABE.decrypt(sk_attrs, ct) -> Option(msg)`

#### Runnable Example

```oven
fn satisfies_policy(user_attrs: Set(Str), required: Set(Str)) -> Bool:
  required <= user_attrs

test "CP-ABE attribute policy subset check":
  alice = { "role:auditor", "dept:crypto", "clearance:top" }
  req   = { "role:auditor", "dept:crypto" }
  assert(satisfies_policy(alice, req))
```

#### Further Reading

- [Goyal, Pandey, Sahai & Waters — Attribute-Based Encryption for Fine-Grained Access Control of Encrypted Data (CCS 2006 / ePrint 2006/309)](https://eprint.iacr.org/2006/309)
- [Bethencourt, Sahai & Waters — Ciphertext-Policy Attribute-Based Encryption (IEEE S&P 2007)](https://ieeexplore.ieee.org/document/4223236)
- [Boneh et al. — Fully Key-Homomorphic Encryption, Arithmetic Circuit ABE and Compact Garbled Circuits (EUROCRYPT 2014 / ePrint 2014/356)](https://eprint.iacr.org/2014/356)

---

## 4. Functional Encryption (`FE` & `IPFE`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `THEORETICAL (INTERFACE)` *(Inner-Product FE `IPFE` is practical; general circuit `FE` requires `iO`)* |
| **Required Assumptions** | `IPFE`: `DDH(G)` / `DCR` / `LWE` · General `FE`: `iO` + `OWF` |
| **Concrete Security** | `IPFE`: 128 b classical (`DDH`) or 128 b PQ (`LWE`) · General `FE`: asymptotic / `iO`-dependent |
| **Standards & Industry Use** | Boneh-Sahai-Waters (2011), Abdalla et al. (2015 `IPFE`); privacy-preserving linear analytics and cryptographic research |
| **Known Attacks & Pitfalls** | Issuing `n` linearly independent `IPFE` function keys `sk_{y_i}` allows full plaintext vector `x` recovery by Gaussian elimination (inherent to `f(x)` leakage, NOT a bug unless overlooked by application!) |
| **ProofOven Detection** | `oven bake` enforces the `FE` admissibility condition `f(x0) == f(x1)` for all queried keys `sk_f` |
| **Recommended Replacement** | Use `IPFE` for linear-function delegation; use MPC or FHE when hiding the function output itself from the evaluator |

#### API & Signatures

- `IPFE.setup(dim: Nat) -> (mpk, msk)`
- `IPFE.keygen(msk, y: Int[*]) -> sk_y`
- `IPFE.encrypt(mpk, x: Int[*]) -> ct`
- `IPFE.decrypt(sk_y, ct) -> Int` *(reveals `inner(x, y)` only)*

#### Runnable Example

```oven
fn inner_prod(x: Int[*], y: Int[*]) -> Int:
  acc = 0
  for i in 0..len(x):
    acc += x[i] * y[i]
  return acc

test "IPFE functional evaluation":
  assert(inner_prod([2, 3, 5], [10, 20, 30]) == 230)
```

#### Further Reading

- [Boneh, Sahai & Waters — Functional Encryption: Definitions and Challenges (TCC 2011 / ePrint 2010/543)](https://eprint.iacr.org/2010/543)
- [Abdalla, Bourse, De Caro & Pointcheval — Simple Functional Encryption Schemes for Inner Products (PKC 2015 / ePrint 2015/017)](https://eprint.iacr.org/2015/017)

---

## 5. Indistinguishability Obfuscation (`iO`)

| Attribute | Details |
| :--- | :--- |
| **Security Status** | `THEORETICAL (INTERFACE)` *(non-practical concretely; central theoretical hub for FE, BZ14, WE)* |
| **Required Assumptions** | Direct `iO` assumption, OR **JLS21** (Jain-Lin-Sahai 2021) theorem from sub-exponential `SXDH` + `LWE` + `LPN(Z_p)` + `PRG_NC0` |
| **Concrete Security** | Theoretical / sub-exponential asymptotic; JLS21 is **quantum-broken** due to `SXDH` (PQ `iO` remains an active research frontier) |
| **Standards & Industry Use** | Garg et al. (2013), Jain-Lin-Sahai (STOC 2021); foundational crypto-complete primitive (implies FE, BZ14 traitor tracing, deniable encryption, witness encryption) |
| **Known Attacks & Pitfalls** | Circuits `C0` and `C1` MUST be **functionally identical on every input** AND **equal in padded size** (`|C0| == |C1|`); using `iO` as Virtual Black-Box (`VBB`) obfuscation is impossible in general (Barak et al. 2001) |
| **ProofOven Detection** | `oven bake` enforces functional equivalence + size-padding preconditions in `iO` hops and flags quantum misuse of JLS21 (`E_ADEQ_QUANTUM_BROKEN_ASSUMP`) |
| **Recommended Replacement** | Use `iO` strictly as a formal theoretical assumption/interface; never deploy heuristic obfuscators as cryptographic `iO` |

#### API & Signatures

- `iO.obfuscate(C: Circuit(A -> B)) -> Circuit(A -> B)`
- `assuming iO` *(or derived via JLS21 assumption cone)*

#### Runnable Example

```oven
level L2
import std.assump.iO

fn circ_a(x: Int) -> Int: (x + 1) * 2
fn circ_b(x: Int) -> Int: (x * 2) + 2

test "Functionally equivalent circuits (iO precondition sanity)":
  for x in 0..16:
    assert(circ_a(x) == circ_b(x))
```

#### Further Reading

- [Jain, Lin & Sahai — Indistinguishability Obfuscation from Well-Founded Assumptions (STOC 2021 / ePrint 2020/394)](https://eprint.iacr.org/2020/394)
- [Garg et al. — Candidate Indistinguishability Obfuscation and Functional Encryption for All Circuits (FOCS 2013 / ePrint 2013/451)](https://eprint.iacr.org/2013/451)
- [Barak et al. — On the (Im)possibility of Obfuscating Programs (CRYPTO 2001 / JACM 2012)](https://dl.acm.org/doi/10.1145/2160158.2160159)
