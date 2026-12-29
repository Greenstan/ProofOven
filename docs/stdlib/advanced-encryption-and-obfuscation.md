# Advanced Encryption, Obfuscation & Frontier Primitives (`std.adv.*`)

As of **Phase 5 (V3.0+)**, all frontier primitives under `std.adv.*` are opt-in and require an explicit `import std.adv.*` (they are not in the default prelude). They are backed by **concrete, pure-Rust `#![forbid(unsafe_code)]`, `wasm32`-compatible implementations** in [`compiler/crates/proofoven-eval/src/stdlib/frontier.rs`](https://github.com/Greenstan/ProofOven/blob/main/compiler/crates/proofoven-eval/src/stdlib/frontier.rs) — runnable directly via `oven roast`, `oven test`, and `oven eval`, and paired with formal modeling hooks for `oven bake`.

```oven
import std.adv.{TraitorTracing, BroadcastEnc, IPFE, ABE, PuncturedPRF, iO, VDF, TLP, FROST, AdaptorSig, PathORAM}
```

---

## 1. Traitor Tracing (`TraitorTracing` — PLBE / BSW06 over `Ristretto255`)

| Attribute | Details |
| :--- | :--- |
| **Implementation Status** | **Implemented (Phase 5)** — concrete PLBE / Boneh–Sahai–Waters index-hiding traitor tracing over `Ristretto255` with per-slot AEAD key wrapping and black-box binary-search tracing |
| **Security Status** | `SECURE` *(classical; Q-broken)* |
| **Required Assumptions** | `DDH(Ristretto255)` + ChaCha20/HMAC-SHA256 AEAD (`PLBE` index-hiding) |
| **Concrete Security** | 126 b classical (`Ristretto255`, `1 <= n <= 64`) / **0 b quantum** (Shor) |
| **Standards & Industry Use** | Boneh–Sahai–Waters (EUROCRYPT 2006) PLBE tracing paradigm, DRM / broadcast piracy forensics |
| **Known Attacks & Pitfalls** | Ciphertexts intentionally omit the `cutoff_i` probe index so a pirate decoder cannot distinguish probe ciphertexts (`encrypt_index`) from normal broadcasts (`encrypt`, i.e., `cutoff_i = 1`); slots `j < cutoff_i` are filled with DDH-indistinguishable random bytes |
| **ProofOven Detection** | `oven bake` checks declared assumptions (`E_ADEQ_UNDECLARED_ASSUMPTION`, `E_ADEQ_QUANTUM_BROKEN_ASSUMP`) and black-box `trace_keys` extraction soundness |
| **Recommended Replacement** | Concrete `TraitorTracing` for up to 64 users; pair with lattice TT (`LWE`) models for post-quantum studies |

#### API & Signatures

- `TraitorTracing.setup(n: Nat) -> (pk, msk)` *(requires `1 <= n <= 64`)*
- `TraitorTracing.keygen(msk, idx: Nat) -> sk` *(1-indexed user `1 <= idx <= n`)*
- `TraitorTracing.encrypt(pk, msg) -> ct` *(normal broadcast equivalent to `cutoff_i = 1`)*
- `TraitorTracing.encrypt_index(pk, msg, cutoff_i: Nat) -> ct` *(index-hiding probe for `1 <= cutoff_i <= n + 1`; decryptable only by `idx >= cutoff_i`)*
- `TraitorTracing.decrypt(sk, ct) -> msg | ()` *(returns `()` on unauthorized/tampered slot)*
- `TraitorTracing.trace_keys(pk, msk, traitor_sks) -> Nat | ()` *(black-box binary-search PLBE tracer returning an implicated traitor index `i* in 1..=n`, or `()` if non-functional)*

#### Runnable Example

```oven
import std.adv.TraitorTracing

test "TraitorTracing PLBE encrypt/decrypt & black-box trace_keys":
  (pk, msk) = TraitorTracing.setup(8)
  sk3 = TraitorTracing.keygen(msk, 3)
  sk6 = TraitorTracing.keygen(msk, 6)
  ct  = TraitorTracing.encrypt(pk, "broadcast-payload")
  assert(TraitorTracing.decrypt(sk3, ct) == "broadcast-payload")

  probe = TraitorTracing.encrypt_index(pk, "probe", 5)
  assert(TraitorTracing.decrypt(sk3, probe) == ())
  assert(TraitorTracing.decrypt(sk6, probe) == "probe")

  traitor = TraitorTracing.trace_keys(pk, msk, [sk3, sk6])
  assert(traitor == 6)
```

#### Further Reading

- [Boneh, Sahai & Waters — Fully Collusion Resistant Traitor Tracing with Short Ciphertexts and Private Keys (EUROCRYPT 2006 / ePrint 2006/045)](https://eprint.iacr.org/2006/045)
- [Boneh & Zhandry — Multiparty Key Exchange, Efficient Traitor Tracing, and More from Indistinguishability Obfuscation (CRYPTO 2014 / ePrint 2013/595)](https://eprint.iacr.org/2013/595)

---

## 2. Broadcast Encryption (`BroadcastEnc` — NNL01 Complete-Subtree Subset-Cover)

| Attribute | Details |
| :--- | :--- |
| **Implementation Status** | **Implemented (Phase 5)** — concrete public-key Complete-Subtree (NNL01 subset-cover) broadcast encryption over `Ristretto255` with `O(log n)` per-user path keys and authenticated recipient-set AAD |
| **Security Status** | `SECURE` *(classical; Q-broken)* |
| **Required Assumptions** | `DDH(Ristretto255)` + ChaCha20/HMAC-SHA256 AEAD |
| **Concrete Security** | 126 b classical (`1 <= n <= 256`, `O(r log(n/r))` header entries for `r` revoked users) / **0 b quantum** |
| **Standards & Industry Use** | Naor–Naor–Lotspiech (CRYPTO 2001) Complete-Subtree subset-cover (Blu-ray AACS), stateless receiver revocation |
| **Known Attacks & Pitfalls** | Any coalition of revoked users `U \ S` holds zero node keys covering subtrees in the minimal cover of `S`; recipient set `S` is authenticated via AAD so header substitution is rejected |
| **ProofOven Detection** | `oven bake` enforces collusion-resistance against revoked user keys and `E_ADEQ_QUANTUM_BROKEN_ASSUMP` under `--quantum` |
| **Recommended Replacement** | Use `BroadcastEnc` for stateless broadcast revocation; use MLS (RFC 9420 TreeKEM) with `MLKEM` for dynamic post-quantum group messaging |

#### API & Signatures

- `BroadcastEnc.setup(n: Nat) -> (pk, msk)` *(requires `1 <= n <= 256`)*
- `BroadcastEnc.keygen(msk, user_id: Nat) -> sk_i` *(issues `O(log n)` path keys from leaf `user_id` to tree root)*
- `BroadcastEnc.encrypt(pk, recipient_set, msg) -> ct` *(computes minimal Complete-Subtree cover for `recipient_set`)*
- `BroadcastEnc.decrypt(sk_i, recipient_set, ct) -> msg | ()` *(returns `()` if `user_id` is revoked / not in `recipient_set`)*

#### Runnable Example

```oven
import std.adv.BroadcastEnc

test "BroadcastEnc NNL01 Complete-Subtree revocation":
  (pk, msk) = BroadcastEnc.setup(8)
  sk2 = BroadcastEnc.keygen(msk, 2)
  sk5 = BroadcastEnc.keygen(msk, 5)
  allowed = [1, 2, 3, 4, 6, 7, 8]
  ct = BroadcastEnc.encrypt(pk, allowed, "group-secret")
  assert(BroadcastEnc.decrypt(sk2, allowed, ct) == "group-secret")
  assert(BroadcastEnc.decrypt(sk5, allowed, ct) == ())
```

#### Further Reading

- [Naor, Naor & Lotspiech — Revocation and Tracing Schemes for Stateless Receivers (CRYPTO 2001)](https://link.springer.com/chapter/10.1007/3-540-44647-8_3)
- [Boneh, Gentry & Waters — Collusion Resistant Broadcast Encryption with Short Ciphertexts and Private Keys (CRYPTO 2005 / ePrint 2005/018)](https://eprint.iacr.org/2005/018)

---

## 3. Inner-Product Functional Encryption (`IPFE` — ABDP15 DDH over `Ristretto255`)

| Attribute | Details |
| :--- | :--- |
| **Implementation Status** | **Implemented (Phase 5)** — concrete Abdalla–Bourse–De Caro–Pointcheval (ABDP15) DDH IPFE over `Ristretto255` with Baby-Step Giant-Step (BSGS) discrete-log recovery of `<x, y>` |
| **Security Status** | `SECURE` *(classical; Q-broken)* |
| **Required Assumptions** | `DDH(Ristretto255)` |
| **Concrete Security** | 126 b classical / **0 b quantum** (Shor) |
| **Standards & Industry Use** | Abdalla et al. (PKC 2015 `IPFE`), privacy-preserving encrypted linear scoring and inner-product analytics |
| **Known Attacks & Pitfalls** | Issuing `dim` linearly independent function keys `sk_{y_i}` allows full plaintext vector `x` recovery by Gaussian elimination (inherent to `f(x)` leakage, not a scheme bug); `decrypt` recovers bounded integer inner products via BSGS |
| **ProofOven Detection** | `oven bake` enforces the FE admissibility condition `<x0, y> == <x1, y>` for all queried keys `sk_y` |
| **Recommended Replacement** | Use `IPFE` for delegated linear evaluation; use MPC or FHE when hiding the inner product output itself |

#### API & Signatures

- `IPFE.setup(dim: Nat) -> (pk, msk)` *(requires `dim >= 1`)*
- `IPFE.keygen(msk, y_vec: Int[*]) -> sk_y` *(derives functional key `<msk, y_vec> mod l`)*
- `IPFE.encrypt(pk, x_vec: Int[*]) -> ct` *(encrypts integer vector `x_vec` under `pk`)*
- `IPFE.decrypt(sk_y, ct) -> Int` *(recovers exact inner product `<x_vec, y_vec>` via BSGS)*

#### Runnable Example

```oven
import std.adv.IPFE

test "IPFE ABDP15 inner-product evaluation":
  (pk, msk) = IPFE.setup(3)
  sk_y = IPFE.keygen(msk, [10, 20, 30])
  ct_x = IPFE.encrypt(pk, [2, 3, 5])
  assert(IPFE.decrypt(sk_y, ct_x) == 230)
```

#### Further Reading

- [Abdalla, Bourse, De Caro & Pointcheval — Simple Functional Encryption Schemes for Inner Products (PKC 2015 / ePrint 2015/017)](https://eprint.iacr.org/2015/017)
- [Boneh, Sahai & Waters — Functional Encryption: Definitions and Challenges (TCC 2011 / ePrint 2010/543)](https://eprint.iacr.org/2010/543)

---

## 4. Attribute-Based Encryption (`ABE` — BSW07 Threshold CP-ABE over `BLS12_381`)

| Attribute | Details |
| :--- | :--- |
| **Implementation Status** | **Implemented (Phase 5)** — concrete Bethencourt–Sahai–Waters (BSW07) threshold Ciphertext-Policy ABE over `ark-bls12-381` Type-3 pairings (`#![forbid(unsafe_code)]`), with per-user secret key randomization preventing multi-user attribute collusion |
| **Security Status** | `SECURE` *(classical; Q-broken)* |
| **Required Assumptions** | Type-3 pairing `SXDH` / generic bilinear group (`BLS12_381`) + ChaCha20/HMAC-SHA256 AEAD |
| **Concrete Security** | ~126–128 b classical (`BLS12_381`) / **0 b quantum** (Shor) |
| **Standards & Industry Use** | Bethencourt–Sahai–Waters (IEEE S&P 2007 `CP-ABE`), ETSI TS 103 458, policy-enforced cloud access control |
| **Known Attacks & Pitfalls** | Collusion of two users holding disjoint attribute sets (`{A}` and `{B}`) cannot combine keys to satisfy a `2-of-2` threshold policy because each user key is bound to an independent randomizer `r_u` in the exponent |
| **ProofOven Detection** | `oven bake` enforces collusion queries in the ABE IND-CPA game and checks declared pairing assumptions |
| **Recommended Replacement** | Use `ABE` for offline policy-based access control; use KEM + ACLs where an online key server is acceptable |

#### API & Signatures

- `ABE.setup() -> (pk, msk)` *(generates `BLS12_381` master public & secret keys)*
- `ABE.keygen(msk, attrs) -> sk` *(issues collusion-resistant key for attribute list/set `attrs`)*
- `ABE.encrypt(pk, required_attrs, threshold: Nat, msg) -> ct` *(encrypts `msg` under `threshold`-of-`required_attrs` Shamir policy)*
- `ABE.decrypt(sk, ct) -> msg | ()` *(recovers `msg` via Lagrange pairing interpolation iff `|user_attrs ∩ required_attrs| >= threshold`; otherwise `()`)*

#### Runnable Example

```oven
import std.adv.ABE

test "ABE BSW07 threshold CP-ABE & collusion resistance":
  (pk, msk) = ABE.setup()
  sk_alice = ABE.keygen(msk, ["role:auditor", "dept:crypto"])
  sk_bob   = ABE.keygen(msk, ["role:auditor"])
  ct = ABE.encrypt(pk, ["role:auditor", "dept:crypto", "clearance:top"], 2, "audit-key")
  assert(ABE.decrypt(sk_alice, ct) == "audit-key")
  assert(ABE.decrypt(sk_bob, ct) == ())
```

#### Further Reading

- [Bethencourt, Sahai & Waters — Ciphertext-Policy Attribute-Based Encryption (IEEE S&P 2007)](https://ieeexplore.ieee.org/document/4223236)
- [Goyal, Pandey, Sahai & Waters — Attribute-Based Encryption for Fine-Grained Access Control of Encrypted Data (CCS 2006 / ePrint 2006/309)](https://eprint.iacr.org/2006/309)

---

## 5. Punctured PRF (`PuncturedPRF`) & Indistinguishability Obfuscation (`iO`)

| Attribute | Details |
| :--- | :--- |
| **Implementation Status** | **Implemented (Phase 5)** — concrete 128-level SHA-256 GGM binary-tree `PuncturedPRF` (emitting a 128-sibling copath) + executable `iO` circuit-obfuscation model and concrete Sahai–Waters `iO`-to-PKE construction (`sw_pke_*`) |
| **Security Status** | `PuncturedPRF`: `SECURE` (`OWF`/SHA-256 PRG, PQ-plausible) · `iO`: `THEORETICAL (EXECUTABLE MODEL)` *(functional obfuscation harness for Sahai–Waters / punctured-programming proofs; not a cryptographic JLS21 obfuscator)* |
| **Required Assumptions** | `PuncturedPRF`: SHA-256 length-doubling PRG / `OWF` · `iO`: formal `iO` assumption (or JLS21: sub-exponential `SXDH` + `LWE` + `LPN(Z_p)` + `PRG_NC0`) |
| **Concrete Security** | `PuncturedPRF`: 128 b classical / ~128 b PQ · `iO`: theoretical / asymptotic (JLS21 is quantum-broken due to `SXDH`) |
| **Standards & Industry Use** | Goldreich–Goldwasser–Micali (1986) punctured PRFs, Sahai–Waters (STOC 2014) "How to Use Indistinguishability Obfuscation", Jain–Lin–Sahai (STOC 2021) |
| **Known Attacks & Pitfalls** | `iO` security requires circuits `C0` and `C1` to be functionally identical on all inputs (`iO.check_equiv(c0, c1, domain) == true`) and equal in padded size; never confuse `iO` with Virtual Black-Box (`VBB`) obfuscation or deploy the executable harness as a production obfuscator |
| **ProofOven Detection** | `oven bake` enforces functional equivalence preconditions in `iO` hops and flags quantum misuse of JLS21 (`E_ADEQ_QUANTUM_BROKEN_ASSUMP`) |

#### API & Signatures

**`PuncturedPRF` (128-level SHA-256 GGM copath):**
- `PuncturedPRF.keygen() -> k` *(samples 32-byte root seed)*
- `PuncturedPRF.eval(k, x) -> Bytes(32)` *(evaluates 128-level GGM tree on `SHA256(x)[0..16]`)*
- `PuncturedPRF.puncture(k, x_star) -> k_punct` *(returns 128 sibling copath nodes hiding `F(k, x_star)`)*
- `PuncturedPRF.eval_punctured(k_punct, x) -> Bytes(32) | ()` *(matches `eval(k, x)` for all `x != x_star`; returns `()` at `x == x_star`)*

**`iO` (Executable Model & Sahai-Waters `iO` -> PKE):**
- `iO.obfuscate(tag, table_or_spec) -> obf` *(salted obfuscated lookup representation for finite circuit tables/maps)*
- `iO.eval(obf, x) -> val | ()` *(evaluates an obfuscated circuit or raw table/spec on input `x`)*
- `iO.check_equiv(c0, c1, domain) -> Bool` *(verifies `eval(c0, x) == eval(c1, x)` for every `x` in `domain`)*
- `iO.sw_pke_keygen() -> (pk, sk)` *(Sahai-Waters punctured-PRF public-key encryption keygen, `STD-04`: `pk` contains only an opaque `obf_handle` referencing an evaluator-managed obfuscated PRF program, with zero `sk.prf_key` bytes or `__obf_prf_key` field leaked into `pk`; bit-exact 3-way parity across VM, AST, and Rust reference modes)*
- `iO.sw_pke_encrypt(pk, msg) -> ct` *(evaluates the opaque `obf_handle` on fresh randomness `r` to derive PRG tag `t` and one-time AEAD key; rejects forged or unknown handles cleanly)*
- `iO.sw_pke_decrypt(sk, ct) -> msg | ()` *(decrypts using the master punctured-PRF key `sk.prf_key`; passing `pk` in place of `sk` fails cleanly)*

#### Runnable Example

```oven
import std.adv.{PuncturedPRF, iO}

test "PuncturedPRF GGM copath & Sahai-Waters iO-PKE":
  k  = PuncturedPRF.keygen()
  kp = PuncturedPRF.puncture(k, "target")
  assert(PuncturedPRF.eval_punctured(kp, "target") == ())
  assert(PuncturedPRF.eval_punctured(kp, "other") == PuncturedPRF.eval(k, "other"))

  (pk, sk) = iO.sw_pke_keygen()
  ct = iO.sw_pke_encrypt(pk, "sahai-waters-msg")
  assert(iO.sw_pke_decrypt(sk, ct) == "sahai-waters-msg")
```

#### Further Reading

- [Sahai & Waters — How to Use Indistinguishability Obfuscation: Deniable Encryption, and More (STOC 2014 / ePrint 2013/454)](https://eprint.iacr.org/2013/454)
- [Jain, Lin & Sahai — Indistinguishability Obfuscation from Well-Founded Assumptions (STOC 2021 / ePrint 2020/394)](https://eprint.iacr.org/2020/394)

---

## 6. Verifiable Delay Function (`VDF` — Wesolowski 2019)

| Attribute | Details |
| :--- | :--- |
| **Implementation Status** | **Implemented (Phase 5)** — concrete Wesolowski (EUROCRYPT 2019) VDF with sequential squaring `y = g^(2^T) mod N`, Fiat–Shamir prime challenge `l = H_prime(g, y, T)`, quotient proof `pi = g^(floor(2^T / l)) mod N`, and `O(log T)` verification |
| **Security Status** | `SECURE` *(classical with `>= 2048`-bit RSA/class-group modulus; Q-broken)* |
| **Required Assumptions** | Sequential squaring in groups of unknown order (`RSW` / Adaptive Root) + `ROM` |
| **Concrete Security** | 128 b classical (with `>= 2048`-bit unknown-order modulus `N`) / **0 b quantum** (Shor) |
| **Standards & Industry Use** | Wesolowski (EUROCRYPT 2019), Chia / Ethereum randomness beacons, unbiasable leader election |
| **Known Attacks & Pitfalls** | Anyone knowing `phi(N)` can shortcut `2^T mod phi(N)` in `O(log T)` time (requires trusted RSA ceremony or imaginary quadratic class groups); `verify` checks `pi^l * g^(2^T mod l) == y (mod N)` |

#### API & Signatures

- `VDF.eval(g: Int, T: Nat, N: Int) -> (y, pi)` *(computes `y = g^(2^T) mod N` and Wesolowski proof `pi`)*
- `VDF.verify(g: Int, y: Int, pi: Int, T: Nat, N: Int) -> Bool` *(fast `O(log T)` verification without repeating `T` squarings)*
- `VDF.challenge_prime(g: Int, y: Int, T: Nat) -> l` *(deterministic Fiat–Shamir 128-bit prime challenge)*

#### Runnable Example

```oven
import std.adv.VDF

test "Wesolowski VDF eval and fast verify":
  N = 104729 * 104743
  (y, pi) = VDF.eval(3, 32, N)
  assert(VDF.verify(3, y, pi, 32, N))
  assert(not VDF.verify(3, y + 1, pi, 32, N))
```

#### Further Reading

- [Benjamin Wesolowski — Efficient Verifiable Delay Functions (EUROCRYPT 2019 / ePrint 2018/623)](https://eprint.iacr.org/2018/623)

---

## 7. Time-Lock Puzzle (`TLP` — Rivest–Shamir–Wagner 1996)

| Attribute | Details |
| :--- | :--- |
| **Implementation Status** | **Implemented (Phase 5)** — concrete RSW (1996) time-lock puzzle with authenticated ChaCha20/HMAC-SHA256 payload locking, sequential `T`-squaring `unlock`, and `O(log T)` trapdoor `lock` / `trapdoor_unlock` when `phi(N)` is known |
| **Security Status** | `SECURE` *(classical with `>= 2048`-bit RSA modulus; Q-broken)* |
| **Required Assumptions** | Repeated Squaring Assumption (`RSW`) / Factoring (`FACT`) |
| **Concrete Security** | 128 b classical (at `>= 2048`-bit `N`) / **0 b quantum** (Shor) |
| **Standards & Industry Use** | Rivest–Shamir–Wagner (1996), sealed-bid auctions, timed-release commitments, MEV protection |
| **Known Attacks & Pitfalls** | Discard `phi_N = (p - 1)(q - 1)` immediately after `TLP.lock` if the puzzle creator should not retain a fast backdoor |

#### API & Signatures

- `TLP.setup(p: Int, q: Int) -> (N, phi_N)` *(validates prime `p, q` and returns `N = p*q`, `phi_N = (p-1)*(q-1)`)*
- `TLP.lock(msg, T: Nat, N: Int, phi_N?: Int) -> (a, c_enc)` *(locks `msg` for `T` sequential squarings; uses fast trapdoor exponentiation when `phi_N` is supplied)*
- `TLP.unlock(a: Int, c_enc: Bytes, T: Nat, N: Int) -> msg | ()` *(performs `T` sequential squarings `a^(2^T) mod N` to open `c_enc`)*
- `TLP.trapdoor_unlock(a: Int, c_enc: Bytes, T: Nat, N: Int, phi_N: Int) -> msg | ()` *(fast `O(log T)` opening using `phi_N`)*

#### Runnable Example

```oven
import std.adv.TLP

test "RSW Time-Lock Puzzle lock, sequential unlock & trapdoor unlock":
  (N, phi_N) = TLP.setup(104729, 104743)
  (a, c_enc) = TLP.lock("sealed-bid-42", 24, N, phi_N)
  assert(TLP.unlock(a, c_enc, 24, N) == "sealed-bid-42")
  assert(TLP.trapdoor_unlock(a, c_enc, 24, N, phi_N) == "sealed-bid-42")
```

#### Further Reading

- [Rivest, Shamir & Wagner — Time-Lock Puzzles and Timed-Release Crypto (MIT LCS TR-684, 1996)](https://people.csail.mit.edu/rivest/pubs/RSW96.pdf)

---

## 8. Threshold Schnorr Signatures (`FROST` — RFC 9591 over `Ristretto255`)

| Attribute | Details |
| :--- | :--- |
| **Implementation Status** | **Implemented (Phase 5)** — concrete RFC 9591 2-round commitment-binding `t`-of-`n` threshold Schnorr signatures over `Ristretto255` with per-signer binding factors `rho_i = H(i, msg, B)` mitigating concurrent ROS/Drijvers attacks |
| **Security Status** | `SECURE` *(classical; Q-broken)* |
| **Required Assumptions** | `DLOG(Ristretto255)` / One-More Discrete Log (`OMDL`) + `ROM` |
| **Concrete Security** | 126 b classical / **0 b quantum** (Shor) |
| **Standards & Industry Use** | IETF RFC 9591 (FROST), Komlo–Goldberg (SAC 2020), custody wallets, threshold validators |
| **Known Attacks & Pitfalls** | Never reuse a `(d_i, e_i)` nonce pair from `nonce_commit` across two signing sessions (nonce reuse leaks the signing share `s_i`); binding factors `rho_i` bind every commitment pair to the message and full commitment list `all_comms` |

#### API & Signatures

- `FROST.keygen(t: Nat, n: Nat) -> (group_pk, shares)` *(Shamir `t`-of-`n` dealer keygen over `Ristretto255`)*
- `FROST.nonce_commit(share) -> (nonces, comm)` *(Round 1: generates single-use `(d_i, e_i)` nonces and `(D_i, E_i)` commitments)*
- `FROST.sign_share(share, nonces, all_comms, msg) -> partial_sig` *(Round 2: computes binding factor `rho_i`, Lagrange coefficient, and signature share `z_i`)*
- `FROST.aggregate(all_comms, shares_z, msg) -> (R, z)` *(aggregates `>= t` partial signatures into a standard Schnorr signature `(R, z)`)*
- `FROST.verify(group_pk, msg, sig) -> Bool` *(verifies standard `Ristretto255` Schnorr signature against `group_pk`)*

#### Runnable Example

```oven
import std.adv.FROST

test "FROST 2-of-3 RFC 9591 threshold Schnorr signing":
  (gpk, shares) = FROST.keygen(2, 3)
  (n1, c1) = FROST.nonce_commit(shares[0])
  (n3, c3) = FROST.nonce_commit(shares[2])
  comms = [c1, c3]
  z1 = FROST.sign_share(shares[0], n1, comms, "tx-payload")
  z3 = FROST.sign_share(shares[2], n3, comms, "tx-payload")
  sig = FROST.aggregate(comms, [z1, z3], "tx-payload")
  assert(FROST.verify(gpk, "tx-payload", sig))
```

#### Further Reading

- [IETF RFC 9591 — The Flexible Round-Optimized Schnorr Threshold (FROST) Protocol for Two-Round Schnorr Signatures](https://datatracker.ietf.org/doc/html/rfc9591)

---

## 9. Adaptor Signatures (`AdaptorSig` — Schnorr over `Ristretto255`)

| Attribute | Details |
| :--- | :--- |
| **Implementation Status** | **Implemented (Phase 5)** — concrete `Ristretto255` Schnorr adaptor signatures supporting `pre_sign`, `pre_verify`, `adapt`, standard Schnorr `verify`, and witness `extract` |
| **Security Status** | `SECURE` *(classical; Q-broken)* |
| **Required Assumptions** | `DLOG(Ristretto255)` + `ROM` |
| **Concrete Security** | 126 b classical / **0 b quantum** (Shor) |
| **Standards & Industry Use** | Scriptless Scripts, Lightning Network PTLCs, cross-chain atomic swaps, Zero-Knowledge Contingent Payments (ZKCP) |
| **Known Attacks & Pitfalls** | Publishing the adapted valid signature `sig = (R + T, s + t)` lets anyone holding `pre_sig` extract the exact witness `t = (s_adapted - s_pre) mod l`; never reuse statement `T = t*G` across unlinkable swaps |

#### API & Signatures

- `AdaptorSig.keygen() -> (sk, pk)` *(samples `Ristretto255` signing keypair)*
- `AdaptorSig.gen_statement() -> (witness_t, stmt_T)` *(samples hard-relation witness `t` and statement `T = t*G`)*
- `AdaptorSig.pre_sign(sk, stmt_T, msg) -> pre_sig` *(produces pre-signature offset by `stmt_T`)*
- `AdaptorSig.pre_verify(pk, stmt_T, msg, pre_sig) -> Bool` *(verifies `s_pre * G == R + c * pk` with challenge over `R + stmt_T`)*
- `AdaptorSig.adapt(pre_sig, witness_t) -> sig` *(completes valid Schnorr signature `(R + T, s_pre + t mod l)`)*
- `AdaptorSig.verify(pk, msg, sig) -> Bool` *(standard Schnorr signature verification)*
- `AdaptorSig.extract(pre_sig, sig) -> witness_t` *(extracts `witness_t` from `(pre_sig, sig)`)*

#### Runnable Example

```oven
import std.adv.AdaptorSig

test "AdaptorSig atomic swap pre-sign, adapt & witness extraction":
  (sk, pk) = AdaptorSig.keygen()
  (t, T)   = AdaptorSig.gen_statement()
  pre      = AdaptorSig.pre_sign(sk, T, "swap-tx")
  assert(AdaptorSig.pre_verify(pk, T, "swap-tx", pre))
  sig      = AdaptorSig.adapt(pre, t)
  assert(AdaptorSig.verify(pk, "swap-tx", sig))
  assert(AdaptorSig.extract(pre, sig) == t)
```

#### Further Reading

- [Aumayr et al. — Generalized Channels from Limited Blockchain Scripts and Adaptor Signatures (ASIACRYPT 2021 / ePrint 2020/476)](https://eprint.iacr.org/2020/476)

---

## 10. Oblivious RAM (`PathORAM` — Stefanov et al. 2013)

| Attribute | Details |
| :--- | :--- |
| **Implementation Status** | **Implemented (Phase 5)** — concrete Stefanov et al. (CCS 2013) binary-tree Path ORAM with randomized position map, client stash, and bottom-up greedy eviction |
| **Security Status** | `SECURE` *(information-theoretic access-pattern obliviousness given independent uniform leaf remapping + semantic-security encryption of tree buckets)* |
| **Required Assumptions** | CSPRNG for uniform leaf remapping (+ IND-CPA encryption for untrusted server storage) |
| **Concrete Security** | Oblivious access pattern: every `access` touches a fresh independent random root-to-leaf path `P(old_leaf)` regardless of whether `"read"` or `"write"` or which `addr` is accessed; stash overflow probability is negligible in stash size for bucket size `Z >= 4` |
| **Standards & Industry Use** | Stefanov et al. (CCS 2013 / JACM 2018), Signal/SGX oblivious databases, encrypted cloud storage |
| **Known Attacks & Pitfalls** | Too-small `bucket_size` (e.g., `Z < 4`) increases client stash growth; server must never observe the client `pos_map` or stash contents |

#### API & Signatures

- `PathORAM.init(num_blocks: Nat, bucket_size: Nat) -> state` *(allocates binary tree, randomized `pos_map`, and empty client `stash`)*
- `PathORAM.access(state, op: Str, addr: Nat, data?) -> (new_state, read_val, leaf_path, stash_size)` *(`op` is `"read"` or `"write"`; remaps `addr` to a fresh random leaf, reads `P(old_leaf)` into stash, performs bottom-up eviction, and returns updated state, value, accessed path node IDs, and resulting stash size)*

#### Runnable Example

```oven
import std.adv.PathORAM

test "PathORAM oblivious write and read":
  st0 = PathORAM.init(16, 4)
  (st1, _, path1, _)    = PathORAM.access(st0, "write", 5, "secret-block")
  (st2, val, path2, _)  = PathORAM.access(st1, "read", 5)
  assert(val == "secret-block")
  assert(len(path1) == len(path2))
```

#### Further Reading

- [Stefanov et al. — Path ORAM: An Extremely Simple Oblivious RAM Protocol (CCS 2013 / JACM 2018)](https://eprint.iacr.org/2013/280)
