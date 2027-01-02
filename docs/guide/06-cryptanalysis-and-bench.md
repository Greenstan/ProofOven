# 06 — Cryptanalysis, Testing & Benchmarking

ProofOven pairs formal proof checking with an integrated, extensible cryptanalysis engine, built-in unit/property testing, wall-clock & Big-$O$ benchmarking, parameter sweeps, and optional GPU acceleration.

---

## 1. Automated Cryptanalysis (`oven attack` / `oven burn`)

`oven attack` (alias `oven burn`) requires **no security claim, theorem, or protocol wrapper**. Unlike `oven bake` (which is claim-gated and returns `○ NO CLAIMS` when a file states no security claim), `oven attack` inspects `.oven` cipher functions directly by executing the user's code inside `proofoven-eval`, alongside three built-in cryptanalysis pillars and user-defined detectors:

| Pillar | Flag | Built-In Attack Capabilities | Output / Certification |
| :--- | :--- | :--- | :--- |
| **Pillar 1: Number-Theoretic & Algebraic** | `--pillar nt` | CRT / Hastad broadcast, Coppersmith (`cuso`), Wiener / Boneh-Durfee, Pohlig-Hellman / BSGS / Pollard-$\rho$, lattice LLL/BKZ (`proofoven-lattice` + optional `flatter`/`fplll`) for ECDSA HNP & small LWE, Grobner bases (`msolve`) | Re-executed key/plaintext recovery witness (`🔥 BURNT`) |
| **Pillar 2: Symmetric Trail Search & `QF_BV`** | `--pillar sym` (`--sym-mode impossible\|boomerang\|rot-xor\|division\|all`) / `--pillar bv` | Compiles `BitWordIR` to MILP (`HiGHS`), SAT (`CaDiCaL`), and pure-Rust **`proofoven-solver`** (CDCL SAT with 1-UIP conflict learning, LRAT proof emission, and `QF_BV` bit-blaster) for differential, linear, impossible-differential, 2-part BCT boomerang, rotational-XOR ARX, and bit-based division-property integral trails + evaluator-backed Caesar (`BRK-19`), 1-query CPA Vigenere (`BRK-20`), 1r/2r Feistel CPA (`BRK-21`), 3r Feistel Luby-Rackoff CCA (`BRK-21-CCA`), and ECB (`BRK-ECB`) breaks | Re-executed distinguisher/key-recovery/quartet witness, Active S-box heatmap, or **Lean 4 LRAT-certified** lower bound (`--certify-lrat`) |
| **Pillar 3: Protocol, Equiv, ZK & Concurrent ROS** | `--pillar proto` / `--pillar equiv` / `--pillar zk` / `--pillar ros` | Clean-room Horn-Clause + Stateful MSR verifier (`--pillar proto`), unbounded symbolic observational/trace equivalence with `diff(L, R)` & Partial-Order Reduction (`--pillar equiv`), **`ConcurrentRosDetector`** (`E_PROTO_CONCURRENT_ROS`), `Picus`-style **`UnderConstrainedCircuitDetector`** + **`AC4` linear-first sparse `F_p` solver** (`solve_ac4_linear_first` under `--pillar zk`), and `ReductionFalsifier` | Independently re-executed `.oventrace.jsonl` / distinguishing trace witness or concrete dual-witness counterexample (`🔥 BURNT`) |

```bash
oven attack caesar.oven --pillar sym
oven attack --pillar sym --sym-mode all
oven attack aes_4r.oven --pillar sym --certify-lrat --tui
oven attack tests/phase06/p62_trace_equiv/rfid_unlinkability_broken.oven --pillar equiv
oven attack tests/phase03b/zk_underconstrained.oven --pillar zk
oven attack schnorr_concurrent.oven --pillar ros
oven attack arx_round.oven --pillar bv
```

### Evaluator-Backed Cipher Probes & Kerckhoffs' Principle

`oven attack` follows Kerckhoffs' principle with **zero function-name triggers**: renaming a cipher from `vigenere_enc` or `feistel_2r` to an arbitrary identifier (`mystery_fn`) produces the same attack, and naming an unbroken cipher `feistel_2r` does not trigger a false positive.

- **Direct `proofoven-eval` execution:** Candidate `.oven` functions are invoked directly inside `proofoven-eval` as black-box oracles on chosen or known inputs. Decryption helpers (such as `(ct - k) % 26`), one-time pads, and 4-round Feistel networks are distinguished behaviorally and spared.
- **Strict verification contract:** `reexecuted_verified: true` is recorded on an `AttackWitness` only after the user's actual `.oven` function ran inside `proofoven-eval` and passed independent re-verification on fresh inputs (or exact mathematical falsification for reduction/Mode B checks).

Built-in evaluator-backed symmetric and classical distinguishers:

| Attack ID | Target & Algorithm | Access Model & Cost | What `proofoven-eval` Verifies |
| :--- | :--- | :--- | :--- |
| **`BRK-19`** | Caesar / monoalphabetic shift (`Z_26` lists or ASCII `Str`) | `KnownPlaintext` (`queries = 1`, `data_bytes = 8`), `KeyRecovery` (plus offline `CiphertextOnly` frequency recovery) | Exhaustive shift recovery across `0..26` confirmed on a fresh plaintext |
| **`BRK-20`** | Repeating-key Vigenere / polyalphabetic cipher (`Z_26` lists or ASCII `Str`) | `ChosenPlaintext` (`queries = 1`, `data_bytes = 20` or `24`), `KeyRecovery` or `Distinguisher` (plus offline `CiphertextOnly` IoC + chi-squared) | **1-query language-agnostic CPA distinguisher:** queries a constant plaintext (`[0; 20]` or `[0; 24]`) and a non-periodic control plaintext with zero English-corpus assumptions; detects exact key periodicity (`Adv = 1.0`), recovers additive keys directly, and re-executes on fresh plaintext |
| **`BRK-21`** | 1-round and 2-round Feistel networks (`(L, R)` tuple or block signatures) | `ChosenPlaintext` (`queries = 1`, `data_bytes = 16` for 1r; `queries = 2`, `data_bytes = 32` for 2r), `Distinguisher` | **1-round CPA:** verifies `C_L == R0` (or `C_R == R0`) across independent trials (`Adv = 1.0`). **2-round CPA:** queries pairs `(L0a, R0)` and `(L0b, R0)` with shared `R0` and verifies `(C_La xor C_Lb) == (L0a xor L0b)` (`Adv = 1.0`). 3-round and 4-round Feistel survive both CPA probes |
| **`BRK-21-CCA`** | 3-round Feistel encryption/decryption pair (Luby-Rackoff) | `ChosenCiphertext` (`queries = 3`, `data_bytes = 48`), `Distinguisher` | **3-query Luby-Rackoff CCA distinguisher:** confirms concrete invertibility `dec(enc(x)) == x` on independent blocks, then runs 2 encryption queries `(S1, T1) = E(L0, R0)`, `(S2, T2) = E(L0 xor delta, R0)` and 1 decryption query `(L3, R3) = D(S1, T1 xor delta)` (or `D(S1 xor delta, T1)` for final-swap variants) checking `R3 == R0 xor S1 xor S2` (or `R0 xor T1 xor T2`, `Adv = 1.0`). 4-round Feistel resists both `BRK-21` and `BRK-21-CCA` |
| **`BRK-ECB`** | Deterministic block-cipher ECB mode | `ChosenPlaintext` (`queries = 1`), `Distinguisher` | Queries repeated blocks `M \|\| M` and verifies `C0 == C1` across independent probes (`Adv = 1.0`) |
| **`BRK-25`** | Two-time pad / additive-mask reuse (`<-$` sample reused by the freshness pass) | `KnownPlaintext` (`queries = 8` across 4 fresh trials), `Distinguisher` | Re-executed on fresh random `(m1, m2)` pairs through `proofoven-eval` using `AttackOptions` / `--seed`; witness emitted only when `c1 xor c2 == m1 xor m2` (or `c1 - c2 == m1 - m2 mod n` for additive masks) holds on all 4 fresh trials |

### Structured `AttackWitness` Fields

Every `AttackWitness` emitted in CLI reports and `--format json` carries structured cryptanalysis metadata so tools and `oven bake`'s claim-gating logic can classify each break precisely:

| Field | Type / Enum Values | Meaning |
| :--- | :--- | :--- |
| **`goal`** | `KeyRecovery` \| `MessageRecovery` \| `Distinguisher` \| `Forgery` \| `SoundnessBreak` \| `PolicyViolation` | Cryptographic security goal broken by the witness |
| **`access_model`** | `CiphertextOnly` \| `KnownPlaintext` \| `ChosenPlaintext` \| `ChosenCiphertext` \| `PassiveTranscript` \| `ActiveProtocol` \| `StaticAudit` | Adversarial oracle or transcript access required by the attack |
| **`queries`** | `u64` (optional) | Number of oracle queries used per distinguishing or recovery run (for example, `1` for `BRK-20` CPA / 1r `BRK-21`, `2` for 2r `BRK-21`, `3` for `BRK-21-CCA`, `0` for offline ciphertext-only) |
| **`data_bytes`** | `u64` (optional) | Concrete input or transcript volume in bytes consumed by the attack |
| **`observed_advantage`** | `f64` (optional) | Measured adversarial advantage (such as `1.0`) confirmed during re-execution |
| **`claimed_bound`** | `f64` (optional) | `None` (`null` / omitted in JSON) in claimless `oven attack` runs; populated only when matched against a stated claim's `bound:` during `oven bake` |
| **`reexecuted_verified`** | `bool` | `true` only when the user's actual `.oven` code executed and passed independent verification on fresh inputs |

### Advanced Symmetric Trail Engines (`--pillar sym --sym-mode`)

Pass `--sym-mode <mode>` with `--pillar sym` to run the Phase 6 symmetric trail analyzers directly:

| `--sym-mode` | Engine | Output & Certification |
| :--- | :--- | :--- |
| **`impossible`** | `find_impossible_differential` | Truncated/exact miss-in-the-middle impossible-differential search (AES, Feistel, custom SPNs) with independent LRAT UNSAT verification (`lrat_verified: true`) |
| **`boomerang`** | `analyze_boomerang_bct` | Exact Boomerang Connectivity Table (BCT) + 2-part upper/switch/lower MILP weight optimization (AES, SPECK-32/64, SPNs) with live concrete boomerang quartet re-execution |
| **`rot-xor`** | `search_rotational_xor_arx` | Rotational-XOR (`RX`) trail search across ARX round functions (`SPECK`, `ChaCha`-style modular addition + rotation + XOR) |
| **`division`** | `search_division_property` | Bit-based MILP/SAT division-property integral distinguisher search verifying balanced output bits with LRAT checking |
| **`all`** | All four engines | Runs all four symmetric trail suites and emits a consolidated JSON/rich report under `sym_engines` |

### `AC4` Linear-First ZK Circuit Solving (`solve_ac4_linear_first`)

Under `--pillar zk` (and `--pillar all`), `oven attack` runs ProofOven's degree-stratified linear-first `AC4` finite-field solver (`proofoven_solver::solve_ac4_linear_first`) over arbitrary prime fields `F_p` (including 254-bit BN254 and 255-bit BLS12-381 scalar primes):

1. Substitutes public inputs into all `zk_tx` constraints in a single pass.
2. Partitions remaining constraints into linear (`deg <= 1`) and nonlinear (`deg >= 2`) sets.
3. Iterates sparse Gauss-Jordan RREF over `F_p` to eliminate uniquely determined linear variables and affine dependencies, substituting back into the nonlinear core until fixpoint.
4. Certifies each circuit in `ac4_audit` as **`OverConstrainedUnsat`** (inconsistent constraints), **`UnderConstrained`** (with two independently verified distinct witnesses `witness_1 != witness_2`, triggering exit `5`), or **`UniquelyDetermined`** (reporting `linear_eliminated_count`).

### Symbolic Observational & Trace Equivalence (`--pillar equiv`)

For anonymity, unlinkability, vote privacy, and strong secrecy, `oven attack <file.oven> --pillar equiv` lowers `.oven` `protocol` blocks containing `diff(left, right)` expressions (or paired Real/Ideal protocols) via the shared CCSA IR bridge (`proofoven-cryptanalysis::trace_equiv`, also available in `proofoven-wasm::trace_equiv`):

- **Equational term algebra:** DH commutativity and inverse cancellation, XOR AC-cancellation, symmetric/asymmetric encryption, signatures, hashes, KDFs, and bilinear pairings (`pair_e`).
- **Sound Partial-Order Reduction (POR):** Negative/positive phase compression reduces multi-thread interleaving blowup while preserving 100% verdict parity with unreduced search.
- **Deterministic safety budgets & witness re-execution:** Strict `max_nodes`, `max_depth`, `max_term_size`, and `timeout_ms` caps prevent OOMs on cyclic terms, and every `Distinguished` counterexample is independently re-executed (`reexecuted_verified: true`) before returning exit `5`.
- **Fixture pair:** Compare `tests/phase06/p62_trace_equiv/rfid_unlinkability_secure.oven` (`Equivalent`, exit `0`) against `rfid_unlinkability_broken.oven` (`Distinguished`, exit `5`).

### Pure-Rust `proofoven-solver` (`CDCL SAT + 1-UIP + LRAT + QF_BV`)

ProofOven ships with a built-in Tier-0 pure-Rust SMT/SAT engine (`proofoven-solver`, zero external C/C++ dependencies required) featuring:
- **CDCL SAT solver** with 2-watched-literals propagation, 1-UIP conflict-driven clause learning, VSIDS activity heuristics, and Luby restarts;
- **LRAT proof logging & verification** so UNSAT bounds (e.g., minimum active S-boxes or trail impossibility) can be independently checked and imported into Lean 4;
- **`QF_BV` bit-blaster** (`--pillar bv`) lowering fixed-width bitvector arithmetic, shifts, rotations, XOR/ADD/MUL, and comparisons directly to CNF for ARX/symmetric trail and algebraic constraint solving.

### `ConcurrentRosDetector` (`E_PROTO_CONCURRENT_ROS`)

Interactive 3-move linear identification and blind-signature protocols (such as plain Schnorr ID or blind Schnorr) become sub-exponentially / polynomial-time forgeable via Wagner's generalized birthday / Benhamouda et al. ROS attacks when executed with high concurrency (`@max_concurrency(> 1)` or `threat concurrent_ros`). Running `oven attack --pillar ros` detects unprotected concurrent linear challenge-response transcripts, emits **`E_PROTO_CONCURRENT_ROS`**, and recommends session/domain-bound Fiat-Shamir hashing or MuSig2-style multi-nonce commitments.

### Tier-0 Clean-Room Symbolic Protocol Verifier (`proofoven-cryptanalysis::symbolic_msr`)

Alongside bounded SMT and concrete falsifiers, ProofOven includes a built-in **pure-Rust, `#![forbid(unsafe_code)]`, `wasm32`-clean** symbolic Dolev–Yao protocol verifier (`proofoven-cryptanalysis::symbolic_msr`, zero external ProVerif/Tamarin dependencies required) combining two complementary engines:

- **Dolev–Yao Equational Term Algebra:** Supports pairing, symmetric/asymmetric encryption, digital signatures, hashing, KDF, Diffie–Hellman exponentiation (`DhExp`), XOR, and bilinear pairings (`pair_e`), with equational normalization (DH commutativity, decryption cancellation, XOR AC-cancellation) and Robinson + finite-variant equational unification.
- **Engine A (ProVerif-Style Horn-Clause Resolution):** Ordered resolution with subsumption pruning, explicit safety budgets, and derivation-tree trace reconstruction.
- **Engine B (Tamarin-Style Stateful Multiset Rewriting / MSR):** Linear-fact consumption, Dolev–Yao intruder knowledge closure, pattern-guided active synthesis, and trace property verification for **Secrecy**, **Injective Agreement**, **Forward Secrecy (FS)**, **Post-Compromise Security (PCS)**, and **Revocation Enforcement**, plus automatic `.oven` `TypedIr` -> MSR lowering (`lower_ir_to_msr_models`, `analyze_ir_symbolic`).
- **Verified Attack & Security Benchmark Suite:** Automatically **catches** classic and modern stateful breaks — **Needham–Schroeder Public-Key (NSPK) MITM**, **Denning–Sacco**, **unauthenticated Diffie–Hellman MITM**, **broken Signal PCS** (missing DH ratchet step), and **MLS remove-without-blanking** — while **verifying** repaired designs including **NSL** (Lowe-fixed Needham–Schroeder), **TLS 1.3 Forward Secrecy**, **Signal Double Ratchet PCS**, and **MLS TreeKEM blanking**.

### Zero-False-Positive Guarantee & Epistemic Horizon Receipts

- **When an attack is found:** Every `AttackWitness` is re-executed against `proofoven-eval` before reporting `🔥 BURNT`.
- **When NO attack is found:** ProofOven **never** prints `"Secure"` from an attack search. Instead, it emits a strict **Epistemic Horizon Receipt** (`NO ATTACK FOUND WITHIN MODEL`) detailing:
  1. Exact attack families searched (e.g., differential up to 4 rounds, bounded SMT depth `k = 6`, LLL dimension `d <= 80`),
  2. Solver budgets and seeds consumed,
  3. Explicitly **unmodeled attack classes** outside the horizon (e.g., algebraic/cube attacks, side-channel power traces, quantum sieving).

Only `oven bake --level L3` with a Lean 4 certificate can issue `✓ BAKED`.

---

## 1.1 Mode B: Targeted Concrete Cryptanalysis (`target.json`, `.oven`, traces)

Beyond `.oven` spec auditing, `oven attack` performs **targeted concrete-instance cryptanalysis** on keys, moduli, ciphertexts, signatures, nonces, S-box tables, and traces. Targets can come from:

- **`target.json`** passed positionally or via `--target` (single target, array, `{"targets":[...]}`, or `{"candidates":[...]}`); `target.json` is also auto-detected next to the `.oven` file or in the current directory.
- **`.oven` artifacts**: top-level maps/constants, `sbox` declarations (`--target sbox:name`), scenario execution (`--target scenario:name` or just the scenario name), and party views/trace events.
- **Saved traces**: `--from-trace run.oventrace.jsonl` accepts both the v2 structured format (`meta`, `event`, `party_view` JSONL records emitted by `--save-trace`) and legacy v1 raw `TraceEvent` lines.
- **RSA key files**: `--target` or a positional path can load PEM (`RSA PUBLIC KEY`, `PUBLIC KEY` SPKI, `RSA PRIVATE KEY`, PKCS#8 `PRIVATE KEY`, `CERTIFICATE`/`X509 CERTIFICATE`), raw DER, OpenSSH `ssh-rsa` public keys, and unencrypted OpenSSH private keys (`OPENSSH PRIVATE KEY`); encrypted keys, non-RSA SPKI keys (EC/Ed25519), and malformed files are rejected explicitly.
- **Strict overrides**: repeatable `--param KEY=VALUE` (rejected if a key is unknown for all targets) and `--select-key`.

Target kinds (`kind` field in JSON, or inferred from map fields in `.oven`):

| `kind` | Required fields | Targeted checks |
| :--- | :--- | :--- |
| `rsa_key` | `n`, `e` | CRT/key validation (`p*q=n`, probable primes, `e*d=1 mod lcm`, `dp/dq/qinv`, CRT decryption round-trip; multi-prime `primes` validation with `product(primes)=n`, lcm relation, and decryption probes), small/even factors, trial division, Fermat, CFRAC (bounded factor base), SQUFOF (<=64-bit moduli), Pollard p-1, Williams p+1, Pollard rho, deterministic ECM, ROCA fingerprint warning, Wiener `d < (1/3) N^(1/4)`, Boneh-Durfee small-`d` Herrmann-May lattice search (deterministic delta sweep up to `N^0.292` within lattice/budget limits), partial `p` Coppersmith MSB/LSB, full `d`/`dp`/`dq` leakage, bounded partial-`d` MSB/LSB search, partial `dp`/`dq` small-`e` k-enumeration Coppersmith, Bellcore single-fault recovery, related-message Franklin-Reiter, stereotyped/short-pad Coppersmith, and unpadded exact e-th root when `c` is supplied |
| `rsa_broadcast` | `e`, `pairs: [{c, n, a?, b?}, ...]` | Håstad broadcast CRT e-th root recovery and affine linear-padded broadcast recovery: monic CRT normalization of `(a_i*m+b_i)^e-c_i` plus univariate Coppersmith (`e <= 9`, use at least `e+1` pairs for margin), with independent affine re-encryption check |
| `rsa_common_modulus` | `n`, `e1`, `c1`, `e2`, `c2` | Common-modulus RSA plaintext recovery via extended-GCD Bezout combination of the two exponents (exact small `g=gcd(e1,e2)`-th root when `g > 1`), with independent re-encryption verification |
| `rsa_moduli` | `moduli: [...]` | Product-tree batch-GCD shared-factor recovery (subquadratic in key count) |
| `discrete_log` | `g`, `h`, `p` (optional `order`, `order_bound`) | Bounded BSGS, Pohlig-Hellman/small-order DLP, and memoryless Pollard-rho fallback for explicit orders, with independent verifier check `g^x == h (mod p)` |
| `ecdsa_hnp` | `curve_order_q` (or `q`), `samples: [{r, s, z, leaked_value?}]` | Repeated-`r` nonce reuse, MSB/LSB leaked-nonce HNP lattice attacks with configurable `bkz_block_size` (honored up to the pure-Rust BKZ cap 20; larger requests clamped and recorded), public-key verification when supplied |
| `small_lwe` | `a`, `b`, `q` (optional bounds) | LLL/BKZ + Babai CVP small-secret recovery and independent verification |
| `custom_sbox` | `table` (power-of-two entries >= 4) | DDT/LAT/BCT differential & linear uniformity audit (`W_SYM_WEAK_SBOX`) |

Additional target fields:

- `rsa_key`: optional `p`, `q`, `d`, `dp`, `dq`, `qinv`, partial-prime hints (`partial_p_msb`, `partial_p_lsb`), partial-exponent hints (`partial_d_msb/lsb`, `partial_dp_msb/lsb`, `partial_dq_msb/lsb` with `{bits, value, p_bits}`), fault material (`faulty_signature`, `signature`, `message`), message-recovery fields (`related_c`, `related_delta`, `message_prefix`, `message_prefix_shift`, `pad_bits`), and multi-prime factor lists (`primes` or `factors`, also via `--param primes=...`). 
- `rsa_common_modulus`: `n`, `e1`, `c1`, `e2`, `c2` — two congruences `c1 = m^e1 mod n`, `c2 = m^e2 mod n`.
- `rsa_broadcast`: each pair may supply `a` and `b` for affine padding `c_i = (a_i*m + b_i)^e mod n_i`; omitted values default to `a=1`, `b=0` for plain broadcast.
- `ecdsa_hnp`: `bkz_block_size` is accepted and clamped to `2..=20`, with the clamping recorded in the horizon bounds.

Product-tree batch-GCD runs across all RSA targets in one invocation, and across `rsa_moduli` lists. Every emitted `AttackWitness` is only reported after an independent pure-Rust re-verification (`reexecuted_verified: true`); smaller/stronger targets with no break return exit `0` and a dynamic Epistemic Horizon Receipt (`NO ATTACK FOUND WITHIN MODEL`) listing only the attacks and bounds actually searched or skipped. `--format json` exposes the report under `concrete_audit`, and `--format sarif` maps verified breaks and policy warnings to SARIF results.

### Deterministic Key Selection & CRT Validation

`--select-key` (with a `candidates` document or multiple key targets) audits every candidate, rejects any with a verified break, policy warning, or inconsistent CRT/private component, and deterministically selects the eligible key with the strongest audited parameter size (stable tie-break by id/label). The rationale always says **accepted within policy and model only; never a proof of security**. CRT validation checks `p*q == n`, probable primality, `e*d ≡ 1 (mod lcm(p-1,q-1))`, `dp/dq/qinv`, and an actual CRT decryption round-trip even when only partial private components are supplied.

```bash
oven attack weak_rsa.json --format json                 # BRK-RSA-WIENER / CRT / GCD etc. (exit 5)
oven attack key.pem --format json                       # Parse PEM/DER/OpenSSH RSA key files
oven attack weak_rsa.der --format json                  # Raw DER RSA key or X.509 certificate
oven attack id_rsa --format json                        # Unencrypted OpenSSH RSA private key
oven attack strong_rsa.json --format json               # NO ATTACK FOUND WITHIN MODEL (exit 0)
oven attack keys.oven --target leak --param curve_order_q=2147483659
oven attack --from-trace reuse.oventrace.jsonl --format json
oven attack candidates.json --select-key --format json
```

### Scripting Custom Lattice Attacks in `.oven`

Alongside automated `oven attack --pillar nt`, you can script custom lattice attacks directly in `.oven` using `std.lattice.Lattice` builders (`Lattice.ntru`, `Lattice.hnp`, `Lattice.knapsack`, `Lattice.kannan`, `Lattice.q_ary_perp`, `Lattice.q_ary_image`) paired with `.lll()`, `.bkz(block_size)`, `.svp()`, and `.cvp()` / `.cvp_exact()`. See [Lattices & Reduction (`Lattice`)](../stdlib/lattices.md) for the full API.

```oven

test "Custom lattice attack scripts: NTRU, knapsack, Kannan CVP, and HNP":
  // 1. Toy NTRU key recovery (N = 7, q = 127)
  L_ntru = Lattice.ntru([2, 55, 98, 51, 116, 107, 16], 127).bkz(20)
  v_ntru = L_ntru.basis[0]
  assert(sum([ x * x | x in v_ntru ]) == 7)

  // 2. Low-density subset-sum / knapsack attack
  L_ks = Lattice.knapsack([3, 7, 15, 31, 63], 49).lll()
  assert(L_ks.is_lll_reduced())

  // 3. Kannan CVP-to-SVP embedding
  B = Lattice([[10, 0], [0, 10]])
  L_emb = Lattice.kannan(B, [11, 19], 1).lll()
  assert(L_emb.dim == 3)

  // 4. Hidden Number Problem lattice construction from leaked-MSB samples
  L_hnp = Lattice.hnp(257, [(17, 42, 4), (91, 113, 4), (205, 19, 4)]).lll()
  assert(L_hnp.modulus == 257)
```

---

## 2. User-Defined `detector` & `attack_model` Plugins

ProofOven's cryptanalysis engine is open-world extensible in user-space `.oven` without forking the compiler. Authors can define custom static/policy detectors (`detector`) and custom attack models (`attack_model`) registered dynamically by `DetectorRegistry`:

| Field | Used In | Type / Values | Purpose |
| :--- | :--- | :--- | :--- |
| **`code`** | `detector`, `attack_model` | `"E_POLICY_..."` / `"E_ATK_..."` | Stable diagnostic identifier surfaced in CLI, JSON, SARIF, and LSP |
| **`severity`** | `detector`, `attack_model` | `"error"` \| `"warning"` | `"error"` fails CI with `🔥 BURNT` (exit `5`); `"warning"` reports without failing unless `--strict` |
| **`min_secparam`** | `detector` | `Nat` (e.g., `128`, `192`, `256`) | Flags any module declaring `secparam lambda < min_secparam` |
| **`require_verify`** | `detector` | `Bool` | Requires receivers to guard untrusted proofs/messages with `verify ... else abort(...)` |
| **`forbid`** | `attack_model` | `Str[*]` (function/primitive names) | Flags calls or imports of disallowed primitives (e.g., `["ECB_encrypt", "MD5", "SHA1"]`) |
| **`repair_hint`** | `detector`, `attack_model` | `Str` | Actionable remediation message printed in Burnt Forensics and LSP quick-fixes |

```oven
detector NoWeakSecParam on proto:
  code = "E_POLICY_NO_WEAK_SECPARAM"
  severity = "error"
  min_secparam = 128
  require_verify = true
  repair_hint = "Raise secparam lambda to at least 128 and add verify checks."

attack_model CustomAudit on all:
  code = "E_ATK_CUSTOM_AUDIT"
  severity = "error"
  forbid = ["ECB_encrypt", "MD5"]
  repair_hint = "Replace ECB_encrypt with AES-GCM or ChaCha20-Poly1305."
```

Run custom plugins alongside built-in pillars via `--plugin <id>` (repeat `--plugin` to enable multiple rules):

```bash
oven attack tests/phase03b/custom_detector_plugin.oven --plugin NoWeakSecParam
oven attack protocol.oven --pillar all --plugin NoWeakSecParam --plugin CustomAudit
```

Every executed custom `detector` and `attack_model` is recorded in the Epistemic Horizon Receipt.

---

## 3. Inline `test` & `property` Blocks (`oven test`)

Write unit tests (KATs) and randomized property tests (with automatic counterexample shrinking) right beside your code. Both `test` and `property` blocks are stripped cleanly during `oven bake`:

```oven fragment
import std.text.{Alpha26, Hex}

test "Caesar known-answer vectors":
  assert(Alpha26.decode(caesar_enc(Alpha26("HELLO"), 3)) == "KHOOR")
  assert(Alpha26.decode(caesar_enc(Alpha26("XYZ"), 3)) == "ABC")

property "Caesar decrypt inverts encrypt" (trials = 10_000):
  len <-$ uniform(0..64)
  pt  <-$ uniform(Z_26[len])
  k   <-$ uniform(Z_26)
  assert(caesar_dec(caesar_enc(pt, k), k) == pt, "round-trip mismatch")
```

```bash
oven test caesar.oven --seed 0x50524F4F46
```

`property` declarations accept only the named argument `trials = <positive integer>` (default `1000` when omitted). A zero, negative, non-integer, overflowing, duplicate, or unknown argument is a parse error instead of silently falling back to a default count.

---

## 4. In-Code `bench` (`time`, `bigo`, `plot`), `oven bigo` & Sweeps

Measure both **concrete wall-clock latency** on your local device and **asymptotic Big-$O$ / $\Theta$ scaling** directly inside `.oven`:

| Helper | Arguments | Notes |
| :--- | :--- | :--- |
| **`time(expr, iters = N, device = ...)`** | `expr`: expression to benchmark; `iters`: iteration count; `device` *(optional)*: `cpu` \| `gpu` \| `auto` | Reports `ns/op` plus the executed/total iteration count; stops early after at least 10 iterations once 500 ms have elapsed. Does not report `p50`, `p95`, or throughput |
| **`bigo(target, vary = (...))`** | `target`: `fn` or `protocol` name; `vary`: parameter ranges `(n: 16..256, delta: 1..16)` | Measures real calls across the first `vary` range and fits an empirical Big-O class; returns an error if the target cannot be called/measured |
| **`plot(xs = ..., ys = ..., title = ...)`** | `xs`, `ys`: numeric lists; `title`: accepted label (currently not rendered by `bench`) | Renders an ASCII sparkline summary from numeric `ys`; non-numeric entries are skipped. In-code `plot(...)` does not write SVG/PGFPlots (`--export-svg`/`--export-pgfplots` are `oven estimate` flags) |

```oven fragment
bench "Cipher & Protocol Scaling":
  // Local device timing: reports ns/op plus executed/total iterations
  time(caesar_enc(Alpha26("THEQUICKBROWNFOX"), 7), iters = 10_000)

  // Empirical operation-count sweep over the vary range
  bigo(caesar_enc, vary = (n: 16..2048))

  // Terminal ASCII sparkline summary
  plot(xs = [16, 32, 64, 128, 256], ys = sweep_times, title = "PSI-CA ms vs |X|")
```

Run benchmarks, complexity analysis, or parallel Monte Carlo parameter sweeps from the CLI:

```bash
oven bench aes128.oven
oven bigo  psi_ca.oven --empirical
oven sweep aes128.oven --runs 100000 --expr '1 == 1' --device auto
```

- **`oven bigo`** statically infers Big-$O$ bounds from `TypedIR`; `--empirical` also runs declared `bench` blocks to compare static and measured complexity.
- **`W_BIGO_MISMATCH`:** If a function or protocol declares `@ Cost { time: O(n) }` but static recurrence analysis or `--empirical` sweeps observe `O(n^2)`, ProofOven emits `W_BIGO_MISMATCH` with the fitted exponent.

---

## 5. Optional GPU Acceleration (`--device` & `@device(gpu)`)

For data-parallel cryptographic workloads — such as batched group exponentiations (`batch_ec_mul`), multi-scalar multiplications (MSM), NTTs (`ntt`/`intt`), Merkle trees (`merkle_root`), and large-scale symmetric sweeps — ProofOven supports optional GPU acceleration (`wgpu` Metal/Vulkan/DX12 and optional CUDA) without changing program semantics or proofs:

```oven fragment
@device(gpu)
fn batch_blind(xs: Bits(256)[*], a: Z_q) -> G[*]:
  [ H(x)^a | x in xs ]

bench "Batch Blinding CPU vs GPU":
  time(batch_blind(dataset, a), iters = 100, device = cpu)
  time(batch_blind(dataset, a), iters = 100, device = gpu)
```

Control device placement globally on the CLI:

```bash
oven sweep aes128.oven --runs 1000000 --device auto   # auto | cpu | gpu
oven bench psi_ca.oven --device gpu
```

- **Zero Proof Impact:** `@device(gpu)` is purely an execution placement hint and is a complete no-op during `oven bake` / Lean 4 lowering.
- **Tier-B `wgpu` WGSL Compute Shaders:** Default release builds are CPU-only (`parallel` feature). The optional `gpu-wgpu` feature must be enabled explicitly (`cargo build --features proofoven-eval/gpu-wgpu`) to compile the `naga`-validated WGSL compute shaders for bulk symmetric cryptanalysis and sweeps; without it, `--device gpu` deterministically falls back to CPU and emits `W_GPU_FALLBACK_CPU`. `oven doctor` reports whether the feature is compiled in.
  - **`AES_SBOX_SWEEP_WGSL`** (`batch_aes_sbox_sweep`) — bit-exact FIPS 197 AES S-box batch sweep on GPU storage buffers.
  - **`ARX_CHACHA_QR_SWEEP_WGSL`** (`batch_arx_qr_sweep`) — bit-exact RFC 8439 ChaCha20 ARX quarter-round batch sweep across 4-word states.
- **Bit-Exact CPU Fallback (`W_GPU_FALLBACK_CPU`):** If no compatible GPU adapter is available or a routine is inherently sequential/stateful, ProofOven falls back cleanly to multi-threaded CPU (`rayon` + `pulp` SIMD) and emits warning `W_GPU_FALLBACK_CPU`.

---

## 6. Binary Constant-Time Disassembly Audit & `dudect` Welch's *t*-Test Suite (`scripts/check_binary_ct.sh`)

To verify that LLVM release optimizations neither emit secret-dependent variable-time division instructions nor introduce statistically distinguishable execution timing across secret classes, run the 4-stage release constant-time audit:

```bash
./scripts/check_binary_ct.sh
```

1. **Release build & disassembly audit (`objdump -d --demangle`):** Compiles `proofoven-eval` in `--release` mode and inspects `libproofoven_eval.rlib` across constant-time EC and ML-KEM symbols (`ct_select*`, `u64x4_lt_ct`, `mlkem_ntt*`, `mlkem_barrett_reduce`) to assert **0 hardware `div`/`idiv`/`udiv`/`sdiv` instructions**.
2. **Release-mode CT & ML-KEM NTT unit checks:** Executes `stage_a_safety_tests` (`test_constant_time`) and `phase3a_stdlib_and_rng_tests` (`test_mlkem_ntt`) under `--release`.
3. **Statistical `dudect` Welch's *t*-test suite (`dudect_ct_tests`):** Implements the Reparaz–Balasch–Verbauwhede (`dudect`, DATE 2017) methodology in pure Rust (`compiler/crates/proofoven-eval/tests/dudect_ct_tests.rs`) with randomized Class-A/Class-B interleaving, 95th-percentile pooled tail cropping, and the standard `|t| <= 4.5` threshold (`p < 10^-5`). Audits:
   - a **positive control leak detector** (`test_dudect_positive_control_detects_leak`) confirming that an intentionally variable-time branch reliably exceeds `|t| > 4.5`,
   - **P-256 scalar multiplication** (`test_dudect_p256_scalar_mul`),
   - **Ristretto255 scalar multiplication** (`test_dudect_ristretto255_scalar_mul`), and
   - **ML-KEM decapsulation implicit rejection** (`test_dudect_mlkem_decaps_implicit_rejection`).

---

## 7. Benchmarks v2 (`B1`–`B10`), Verifier Correctness Suite & Historical Reports

### 7.1 Benchmarks v2 Cross-Tool Scaling Suite (`benchmarks/v2/RESULTS.md`)

[`benchmarks/v2/RESULTS.md`](https://github.com/Greenstan/ProofOven/blob/main/benchmarks/v2/RESULTS.md) records 10 scaling sweeps (`B1`–`B10`) comparing **ProofOven VM (`roast`)** and **ProofOven AOT (`cook --to bin`)** against **Python 3** (pure + PyCA `cryptography`), **Rust** (`release`), **C** (`gcc -O3`), **Bun**, **Live Lean 4.16.0** (`lake env lean`), and **Live Z3 5.5.0**, alongside normalized LOC/character counts for canonical **Cryptol**, **EasyCrypt**, **ProVerif**, **Tamarin**, and **ProofFrog** reference specs. All runs were measured sequentially (1 warmup + 3 measured runs per sweep point on AMD EPYC 7282 / Linux x86_64):

| ID | Workload | Max Sweep | ProofOven LOC (Chars) | ProofOven Wall (ms) | Python Wall (ms) | Rust Wall (ms) | vs Python |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | :--- |
| **B1** | Classical Ciphers (Caesar + Vigenere + 4r Feistel) | `N=5000` | 51 (1757) | 6.92 *(AOT)* | 188.50 | 5.07 | 27.2x faster |
| **B2** | From-Scratch AES-128 (Full FIPS 197) | `N=500` | 98 (2309) | 3.53 *(AOT)* | 3163.30 | 28.27 | 896.1x faster |
| **B3** | Modern AEAD + Hash (AES-128-GCM + ChaCha20-Poly1305 + SHA-256) | `N=5000` | 20 (1032) | 133.27 | 604.08 | 55.04 | 4.5x faster |
| **B4** | Math (CRT/egcd/inv/prime) + P-256 ECC + Shamir (3,5) SS | `N=500` | 17 (546) | 200.43 | 2588.11 | 2369.95 | 12.9x faster |
| **B5** | Multi-Round Reactive PSI-CA (ECDH / Ristretto255) | `\|X\|=128, delta=4` | 104 (3995) | 215.57 | 270.60 | 151.67 | 1.3x faster |
| **B6** | NIST FIPS 203 ML-KEM-768 (KeyGen + Encaps + Decaps) | `N=250` | 8 (185) | 184.95 | 4274.01 | 148.68 | 23.1x faster |
| **B7** | BLS12-381 Type-3 Pairings + FROST (t, N) Threshold Schnorr | `signers=20` | 37 (1154) | 113.65 | 9340.49 | 165.50 | 82.2x faster |
| **B8** | Traitor Tracing (PLBE) + BroadcastEnc (NNL01) + IPFE (ABDP15) | `users=64` | 46 (1871) | 135.60 | 878.24 | 98.43 | 6.5x faster |
| **B9** | Wesolowski VDF + RSW TLP + Stefanov Path ORAM | `T=4096` | 24 (857) | 20.66 | 59.60 | 14.36 | 2.9x faster |
| **B10** | Live Formal Suite (3 L3 Lean 4 Bakes / 24 Exotic / 12 Symbolic MSR) | `Live Suite` | 130 (4397) | 1986.15 *(L3)* | — | — | 243.17 ms Exotic · 291.71 ms MSR |

On `B10`, direct `lake env lean` ran in `1485.61 ms` (162 LOC) and Z3 SMT-LIB2 bounded NSPK/NSL/TLS ran in `34.99 ms` (63 LOC).

### 7.2 50-Case Formal Verifier Correctness & Assumption-Perturbation Suite

[`benchmarks/v2/correctness_suite/CORRECTNESS_REPORT.md`](https://github.com/Greenstan/ProofOven/blob/main/benchmarks/v2/correctness_suite/CORRECTNESS_REPORT.md) audits the live verifier (`oven 0.1.0` + Lean 4.16.0 + Z3 5.5.0) across **50 `.oven` specifications** (**82/82** CLI verification checks passing, total wall time `65.52 s`) plus **12/12** live Symbolic MSR protocol tests (`20.08 s`):

| Category | Cases Passed | CLI Sub-Checks | Avg Wall Time (ms) | Scope |
| :--- | :---: | :---: | ---: | :--- |
| **A: Proven Strong** | 14/14 | 29/29 | 1763.5 | Perfect IT (OTP, Shamir, 2-server PIR), Feistel, ElGamal, Schnorr FS, PSI-CA, ML-KEM-768 QROM, FROST, PLBE/NNL01, Signal, MLS TreeKEM |
| **B: Broken & Rejected** | 14/14 | 19/19 | 12.1 | Classical breaks (`BRK-19`..`21`), broken primitives (`E_BROKEN_PRIMITIVE`), Frozen Heart, nonce reuse, under-constrained ZK, ROS, stateful collapse, falsified 1/4 bound |
| **C: Weak & Tightness Collapse** | 4/4 | 4/4 | 9.3 | RSA-1024 (`80.0 b`), P-192 (`96.0 b`), Schnorr forking collapse (`56.0 b`), multi-user hybrid collapse (`98.0 b`) |
| **D: Exotic & Mutants** | 6/6 | 10/10 | 1035.3 | BB84 valid vs linear `QReg` clone (`E_TYPE_LINEAR_USE_AFTER_MOVE`), Signal valid vs missing `on_heal` (`E_ADEQ_MOBILE_MISSING_ON_HEAL`), Wesolowski VDF, Sahai-Waters `iO` -> PKE |
| **E: Assumption Perturbations** | 12/12 | 20/20 | 1193.1 | Controlled A/B deltas: drop `DDH`, weaken `KnowledgeSoundness`, swap `AES-GCM -> ECB` / `SHA256 -> MD5`, classical vs `--quantum` (ElGamal `0.0 b` vs ML-KEM `164.0 b` vs OTP `inf`), `admit` under `--strict`, false `bound: 0`, missing replay guard, Abadi-Needham Principle 5 |
| **E+: Symbolic MSR Suite** | 12/12 | 12/12 | 1673.0 | `symbolic_msr_tests`: NSPK MITM, NSL, Denning-Sacco, DH MITM, TLS 1.3 FS, Signal PCS, MLS blanking, Horn resolution, IR lowering, static RSA FS |

```bash
# Re-run Benchmarks v2 scaling sweeps (B1-B10)
python3 benchmarks/v2/run_benchmarks_v2.py --trials 3

# Re-run the 50-case verifier correctness & assumption-perturbation suite (+ 12 Symbolic MSR)
python3 benchmarks/v2/correctness_suite/run_correctness_suite.py
```

### 7.3 Historical Phase 0–1 & Phase 4 Reports

- **Phase 4 Benchmarks (W1–W7):** Wall-clock latency, CPU time, Peak RSS, and live Lean 4 certification timings are archived in [`benchmarks/phase04_cross_tool/RESULTS.md`](https://github.com/Greenstan/ProofOven/blob/main/benchmarks/phase04_cross_tool/RESULTS.md) (`python3 benchmarks/phase04_cross_tool/run_phase4_benchmarks.py --trials 5`).
- **Phase 0–1 Cross-Tool Benchmarks:** Earlier head-to-head runs against Python 3, Rust, Cryptol, EasyCrypt, and ProVerif are archived in [`benchmarks/phase01_cross_tool/RESULTS.md`](https://github.com/Greenstan/ProofOven/blob/main/benchmarks/phase01_cross_tool/RESULTS.md) ([`results.json`](https://github.com/Greenstan/ProofOven/blob/main/benchmarks/phase01_cross_tool/results.json), `python3 benchmarks/phase01_cross_tool/run_benchmarks.py`).

## Further Reading

- [Benhamouda, Lepoint, Loss, Orrù & Raykova — On the (In)security of ROS (EUROCRYPT 2021 / ePrint 2020/945)](https://eprint.iacr.org/2020/945)
- [Cruz-Filipe, Heule, Hunt, Kaufmann & Schneider-Kamp — Efficient Certified RAT Verification (LRAT, CADE 2017)](https://link.springer.com/chapter/10.1007/978-3-319-63046-5_14)
- [Sun et al. — Automatic Security Evaluation and (Related-key) Differential Characteristic Search (MILP, ASIACRYPT 2014 / ePrint 2013/676)](https://eprint.iacr.org/2013/676)
- [Albrecht et al. — Lattice Estimator](https://github.com/malb/lattice-estimator)
- [CLAASP — Cryptographic Library for Automated Analysis of Symmetric Primitives](https://github.com/Crypto-TII/claasp)

Next: explore the [Standard Library](../stdlib/README.md) or the [CLI Commands Reference](../cli/commands.md).
