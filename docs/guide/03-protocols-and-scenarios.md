# 03 — Protocols & Scenarios

ProofOven models interactive multi-party cryptography using three cleanly separated constructs:
1. **`functionality`** — The ideal stateful reactive specification `F` (what the protocol *should* compute and what it is allowed to leak).
2. **`protocol`** — The concrete multi-party implementation `Pi` (manual rounds, loop-driven rounds, or reactive `on` handlers).
3. **`scenario`** — Reproducible execution harnesses mixing exact inputs, seeded random draws, constrained sets, algorithmic generators, pinned coin tapes, and adversarial injections.

---

## 1. Ideal Functionalities (`functionality`)

An ideal functionality declares its `parties`, persistent `state`, allowed `leakage`, and reactive `on input(...)` handlers. Below are standard Private Set Intersection (`F_PSI`), Cardinality (`F_PSI_CA`), and Sum (`F_PSI_SUM`) ideal functionalities:

```oven
// Standard Private Set Intersection Cardinality (PSI-CA)
functionality F_PSI_CA:
  parties: S, C
  state:   server_set = empty_set
  leakage: set_sizes: (Nat, Nat)

  on input(S, InitSet(Y)):
    server_set = Y
    leak(set_sizes = (|Y|, 0))

  on input(C, QuerySet(X)):
    card = |X inter server_set|
    leak(set_sizes = (|server_set|, |X|))
    deliver(C, Card(card))

// Stateful multi-round PSI-CA (repeated adaptive queries across delta rounds)
functionality F_MultiRound_PSI_CA(delta: Nat):
  parties: S, C
  state:   server_set = empty_set, round_idx = 0
  leakage: round_sizes: (Nat, Nat)

  on input(S, InitSet(Y)):
    server_set = Y
    leak(round_sizes = (|Y|, 0))

  on input(C, QueryRound(X_r)) when round_idx < delta:
    round_idx = round_idx + 1
    card_r = |X_r inter server_set|
    leak(round_sizes = (|server_set|, |X_r|))
    deliver(C, RoundCard(round_idx, card_r))
```

Because `F_MultiRound_PSI_CA` maintains persistent state (`server_set`, `round_idx`) across repeated `QueryRound` calls, ProofOven's Model Adequacy Gate automatically recognizes it as a **reactive stateful functionality** and refuses single-round IND shortcuts (see [05 — Security Proofs & Baking](05-proofs-and-baking.md) and [Case Study: PSI-CA](../reference/case-study-psi-ca.md)).

---

## 2. Manual vs. Loop-Driven Multi-Round Protocols

Both styles compile to the exact same canonical `ProtoIR`.

### Protocol Header Clauses & Arguments

| Clause | Syntax / Arguments | Purpose |
| :--- | :--- | :--- |
| **`parties`** | `parties: C, S` or `parties: [C, S]` | Declares protocol participants explicitly (optional when inherited from `realizes F`; recommended on standalone L2/L3 protocols). Accepted in the header or inside the body; duplicate party labels and duplicate `parties:` clauses are rejected (`E_DUPLICATE_DECL` / parse error). |
| **`realizes`** | `realizes F_Name(args...)` | Links the protocol to its ideal `functionality` (required for simulation-based `oven bake`) and inherits `F_Name`'s `parties:` automatically; repeated `realizes` clauses are parse errors |
| **`requires`** | `requires ZKP.KnowledgeSoundness, ZKP.HVZK` | Declares primitive capabilities and assumptions checked by Adequacy Gate 3 and header resolution (`E_PROVER_UNKNOWN_ASSUMPTION` / `E_PROVER_UNKNOWN_ASSUMPTION_ARG` for unresolved names/arguments). Boolean preconditions such as `requires delta >= 1` are allowed. |
| **`assuming`** | `assuming DDH(G), DLOG(G)` or `DDH(G) \| MLWE(...)` | Declares computational hardness assumptions checked by Adequacy Gate 4, header resolution, and `oven estimate` (unknown assumptions/arguments fail with `E_PROVER_UNKNOWN_ASSUMPTION` / `E_PROVER_UNKNOWN_ASSUMPTION_ARG`) |
| **`threat`** | `threat <mode> [<adaptivity>] (<t-of-n>, <class>)` | `mode`: `semi-honest` \| `malicious` \| `covert`; `adaptivity`: `static` \| `adaptive`; `class`: `PPT` \| `QPT` \| `unbounded` |
| **`oracles`** | `oracles H: RandomOracle("tag"), G: QROM("tag2")` | Declares domain-separated oracle models from the closed set `RandomOracle`, `QROM`, `AGM`, `GGM` (each with one argument; `RandomOracle`/`QROM` tags must be string literals). `ROM` is a deprecated alias of `RandomOracle` and still accepted for one release. Unknown models fail with `E_SYN_UNEXPECTED_TOKEN`; duplicate oracle names fail with `E_DUPLICATE_DECL`. |
| **`channels`** | *(removed)* | Not implemented; `channels:` clauses are rejected with `E_SYN_UNEXPECTED_TOKEN`. Use inline message arrows `A -> B: expr` for transcripts and channel views. |

Protocol header clauses are single-valued: repeating `parties`, `realizes`, `requires`, `assuming`, `threat`, `oracles`, or `channels` in the same protocol header is a parse error. Duplicate top-level protocol names emit `E_DUPLICATE_DECL`.

### Party Declarations, Inheritance & `t-of-n` Validation (Adequacy Gate 7)

ProofOven validates party lists and corruption thresholds statically during `oven check` and `oven bake`:

1. **Functionalities require `parties:`** (unless using a dynamic `cohort`): omitting `parties:` triggers `E_ADEQ_MISSING_PARTIES`.
2. **Protocols inherit `parties:` from `realizes F`**: if `protocol P realizes F` omits `parties:`, it automatically inherits `F.parties`. If `P` also writes `parties:` explicitly, its party set must match `F.parties` (`E_ADEQ_PARTY_MISMATCH` otherwise).
3. **Typo-proof party labels**: whenever a protocol has a declared or inherited party set, every party used in `P: ...`, `P -> Q: ...`, `send`, `deliver`, or `on input(P, ...)` must belong to that set (`E_ADEQ_UNKNOWN_PARTY` otherwise).
4. **Standalone L2/L3 reminder**: standalone protocols (no `realizes` and no `cohort`) stay silent at `L0`/`L1` for quick sketches, and emit `W_ADEQ_MISSING_PARTIES` at `L2`/`L3` (promoted to an error under `oven bake --strict`).
5. **Concrete `t-of-n` consistency**: concrete thresholds like `1-of-3` in `threat` are checked so `n >= 1`, `t <= n`, and `n` does not exceed the protocol's declared/inherited party capacity (`E_ADEQ_THREAT_PARTY_COUNT`). Subset corruption (such as `1-of-2` servers among `[Client, Server0, Server1]`) and symbolic `t-of-n` thresholds remain valid.

### Style A: Manual Round-by-Round (`round 1:`, `round 2:`, `round 3:`)

Ideal for 2–4 round protocols such as Schnorr identification, ECDH-PSI, PSI-CA, PSI-SUM, OT, and AKE handshakes:

```oven
protocol SchnorrID(G: PrimeOrderGroup(lambda))
  threat malicious static (1-of-2, PPT)
:
  round 1:
    P: r <-$ Z_q
       A = g^r
       log("P.commit", A)
    P -> V: A

  round 2:
    V: c <-$ Z_q
       log("V.challenge", c)
    V -> P: c

  round 3:
    P: z = r + c * sk
    P -> V: z
    V: verify g^z == A * pk^c else abort("bad_schnorr_response")
       output true
```

#### Standard DH-Based PSI, PSI-CA, and PSI-SUM

```oven
// Standard ECDH-PSI (reveals exact intersection X inter Y to client C)
protocol ECDH_PSI(G: PrimeOrderGroup(lambda))
  assuming DDH(G)
  threat   semi-honest (1-of-2, PPT)
  oracles  H: RandomOracle("psi/h2g")
:
  round 1:
    C: a <-$ Z_q
       A_list = [ H(x)^a | x in X ]
    C -> S: A_list

  round 2:
    S: b <-$ Z_q
       B_list = [ u^b | u in A_list ]
       Y_tags = shuffle([ H(y)^b | y in Y ])
    S -> C: (B_list, Y_tags)

  round 3:
    C: S_set = { t^a | t in Y_tags }
       out = { X[i] | i in 0..len(X) if B_list[i] in S_set }
       output out

// Standard PSI-SUM (homomorphically sums server payloads v_y for y in X inter Y)
protocol PSI_SUM(G: PrimeOrderGroup(lambda))
  assuming DDH(G)
  threat   semi-honest (1-of-2, PPT)
  oracles  H: RandomOracle("psi_sum/h2g")
:
  enc = ElGamal.Exp(G)
  round 1:
    C: a <-$ Z_q
       (pk, sk) <-$ enc.keygen()
       A_list = shuffle([ H(x)^a | x in X ])
    C -> S: (pk, A_list)

  round 2:
    S: b <-$ Z_q
       A_ab = { u^b | u in A_list }
       pairs = shuffle([ (H(y)^b, enc.encrypt(pk, v_y)) | (y, v_y) in Y_vals ])
    S -> C: (A_ab, pairs)

  round 3:
    C: acc = enc.encrypt(pk, 0)
       count = 0
       for (tag, ct) in pairs:
         if tag^a in A_ab:
           acc = enc.hom_add(acc, ct)
           count += 1
       total = enc.decrypt_small(sk, acc, max_sum)
       output (count, total)
```

### Style B: Loop-Driven Multi-Round (`round r in 1..=delta:`) & Reactive `on` Handlers

Ideal for parameterized `delta`-round reactive protocols or data-dependent stopping conditions:

```oven
functionality F_MultiRound_PSI_CA(delta: Nat):
  parties: C, S
  state:   round_idx = 0
  on input(S, InitSet(Y)):
    round_idx = 0
  on input(C, RoundUpdate(X_r)):
    round_idx += 1
    deliver(C, RoundCard(round_idx, |X_r|))

protocol MultiRound_PSICA(ZKP: SigmaBullets, delta: Nat, m_max: Nat)
  realizes F_MultiRound_PSI_CA(delta)
  requires ZKP.KnowledgeSoundness, ZKP.HVZK
  assuming DDH(G), DLOG(G)
  threat   malicious static (1-of-2, PPT)
  oracles  H: RandomOracle("psica/round_w")
:
  enc = ElGamal.ThresholdExp(G, 2-of-2)
  state: last_round = 0, acc = enc.zero()

  round r in 1..=delta:
    C: (C_r, wit) <-$ enc.encrypt_batch(pk, X_r)
       pi_C       <-$ ZKP.prove("psica/c", (r, C_r), wit)
    C -> S: (r, C_r, pi_C)

    S: verify r == last_round + 1                    else abort("replay")
       verify ZKP.verify("psica/c", (r, C_r), pi_C) else abort("bad_zkp_c")
       w = H(r, C_r)
       acc = enc.hom_add(acc, enc.rerand_mul(pk, C_r, w))
       last_round = r
       (d_r, pi_S) <-$ enc.partial_dec_with_proof(sk_s, acc)
    S -> C: (r, d_r, pi_S)

    C: verify ZKP.verify("psica/s", (r, d_r), pi_S) else abort("bad_zkp_s")
       output RoundCard(r, enc.combine_dlog_small(sk_c, d_r, m_max))
```

You can also define event-driven reactive protocol handlers directly using `on recv(chan, pat)`, `on input(party, pat)`, `on query(...)`, `on corrupt(party)`, and the canonical `on_heal(...)` hook (`on heal(...)` is accepted as a legacy spelling and normalized by `oven fmt`). Handler triggers are a closed set (`input`, `recv`, `query`, `corrupt`, `heal`, `corrupt_msg`, `leakage`); unknown triggers are parse errors. `party P(params)` parameter lists are not supported (rejected at parse time), and `abort(...)` messages must be string literals or omitted. Functionality bodies accept only `parties:`, `state:`, `leakage:`, `cohort`, and `on ...` handlers, so misspelled clauses cannot silently become party blocks or statements.

### Inline Message Arrows (`A -> B: expr`)

`C -> S: (r, C_r, pi_C)` is clean syntactic sugar for sending a typed message from party `C` to party `S` over the declared channel, automatically recording it in both parties' `PartyView` transcripts and the time-travel trace stream.

---

## 3. Direct Calls, `PartyView` Logging & `print` / `log` / `assert`

Every `protocol` is directly callable as an expression — passing per-party inputs by name:

```oven fragment
res = SchnorrID(P.sk = sk, V.pk = pk)
assert(res.V.output == true, "honest Schnorr must accept")

// Inspect complete per-party views (inputs, outputs, coins, messages, RO queries, abort status)
print("Verifier output =", res.V.output)
log(res.views.P, res.views.V)
assert(res.aborted == None and res.views.V.aborted == None)
```

#### `PartyView` Fields & Protocol Result Inspection

Every `res.views.<Party>` object exposes eight read-only inspection fields:

| Field | Type | Description |
| :--- | :--- | :--- |
| `.party` | `Str` | Party name (`"P"`, `"V"`, `"C"`, `"S"`, ...) |
| `.inputs` | `Map` | Named inputs supplied to the party |
| `.outputs` | `Str[*]` | Formatted outputs emitted by `output ...` |
| `.sent` | `(Int, Str, Str)[*]` | Sent messages recorded as `(round, to_party, formatted_msg)` |
| `.received` | `(Int, Str, Str)[*]` | Received messages recorded as `(round, from_party, formatted_msg)` |
| `.coins` | `(Str, Str)[*]` | Recorded random draws `(label, formatted_value)` |
| `.ro_queries` | `(Str, Str, Str)[*]` | Random Oracle queries `(oracle_name, formatted_input, formatted_output)` |
| `.aborted` | `Str \| Unit` | Abort reason string if the party executed `abort("...")`, otherwise `Unit` (top-level `res.aborted` mirrors the first protocol abort) |

- **`print(...)`** — Prints formatted values to the execution output / trace log.
- **`log(...)`** — Emits structured trace events (party inputs, outputs, coins, round transitions, `PartyView` snapshots) viewable in `oven roast` and `oven trace --tui`.
- **`assert(cond, "msg")`** — Runtime assertion checked during `oven roast`, `oven eval`, `oven sweep`, and `oven test`; failures raise a runtime error (`ControlFlow::Error`).
- **`verify cond else abort("msg")`** — Protocol guard checked inside party handlers; failures set the party's `.aborted` view (`ControlFlow::Abort`) and return an aborted protocol result so scenarios can assert `no_abort`/`abort_on_replay`.
- **`abort("msg")`** — Explicit protocol abort with the same `ControlFlow::Abort` channel as a failed `verify`; use `assert` for test/check code and `verify`/`abort` for protocol guards.

> **Proof Purity Guarantee:** `print`, `log`, and `bench` compile to zero-effect trace/profiling annotations and are **automatically stripped** during Lean 4 proof lowering (`oven bake`), so instrumenting your code for debugging never alters its mathematical semantics.

---

## 4. Concrete Primitives vs. Ideal Stubs (`stub` & `using`)

When prototyping or analyzing a protocol, you often want to run the **exact same protocol** once with a concrete primitive (like `SHA256` or `AES128`) and once with an idealized stub (like a lazy `RandomOracle` or `IdealPRF`). Declare a `stub` and swap implementations via `using`:

```oven fragment

stub H_ideal : Bits(*) -> Bits(256) as RandomOracle
stub F_ideal : (Bits(64), Bits(64)) -> Bits(64) as IdealPRF

// Run with concrete SHA256
res_real = MultiRound_PSICA(using H = SHA256)(
  S.InitSet    = { 0x01, 0x02, 0x03 },
  C.QueryRound = [ { 0x02, 0x99 } ]
)

// Swap to ideal lazy Random Oracle with zero edits to the protocol
res_stub = MultiRound_PSICA(using H = H_ideal)(
  S.InitSet    = { 0x01, 0x02, 0x03 },
  C.QueryRound = [ { 0x02, 0x99 } ]
)
```

You can also override stubs from the CLI without modifying source code:

```bash
oven roast psi_ca.oven --using H=SHA256
oven roast psi_ca.oven --using H=H_ideal
```

### Property-Directed L0 Stubs & `oven resolve`

When designing a new protocol, you can specify the security properties, operational interface, threat model, minimum bit-security, and executable behavioral laws a primitive must satisfy instead of picking a concrete cipher up front:

```oven
level L1

stub Channel : AEAD:
  properties: [AEAD, IND_CCA2, CONSTANT_TIME]
  view: [stateless, public_nonce]
  forbid: [QUANTUM_BROKEN]
  threat: QPT
  min_bits: classical 256, quantum 128
  law roundtrip(k, n, m, ad): dec(k, n, enc(k, n, m, ad), ad) == m
  law nonce96: nonce_len == 96
```

Supported constraint clauses inside a `stub` block:

| Clause | Purpose |
| :--- | :--- |
| **`properties:`** | Required cryptographic capability tags (closed set validated by `oven check`; unknown tags fail with `E_SYN_UNEXPECTED_TOKEN`; e.g., `AEAD` implies `IND_CCA2` and `INT_CTXT`, `LENGTH_EXTENSION_IMMUNE`, `ADDITIVE_HOMOMORPHIC`, `PQ_SAFE`) |
| **`view:`** | Required operational traits (closed set: `stateless`, `public_nonce`, `unkeyed`, `randomized_api`, `associated_data`, etc.; unknown traits fail with `E_SYN_UNEXPECTED_TOKEN`) |
| **`forbid:`** | Disallowed capability tags (validated closed set, such as `QUANTUM_BROKEN`) |
| **`threat:`** | Adversary class (`PPT`, `QPT`, or `Unbounded`; unknown levels fail with `E_SYN_UNEXPECTED_TOKEN`) |
| **`min_bits:`** | Minimum concrete bit-security margins (`classical <N>, quantum <M>`) |
| **`law <name>(args): <expr>`** | Executable behavioral laws evaluated across seeded `proofoven-eval` trials to filter candidates with concrete counterexamples |

The `as <IdealModel>` annotation on a `stub` is parsed and stored as a structured ideal-model descriptor (kind, name, and arguments, e.g. `RandomOracle("domain")`, `IdealPRF`, `F_OT(args)`), and the prover/estimator key off that structured descriptor rather than debug text or substring matching.

Use `oven resolve` to inspect ranked matches, emit `--using` flags, or materialize concrete imports into source:

```bash
oven resolve app.oven --quantum                 # Ranked candidates (or impossible/MUS diagnosis)
oven resolve app.oven --emit-using              # Print --using Stub=Primitive flags
oven roast app.oven --auto-resolve              # Bind rank-1 matches for L0/L1/L2 execution
oven bake app.oven --auto-resolve --suggest-primitives
oven resolve app.oven --write                   # Materialize concrete `import ... as Stub` into app.oven
```

**L3 Explicit-Pinning Rule:** Auto-resolving unpinned stubs is convenient during L0-L2 exploration, but `oven bake --strict --auto-resolve` at `level L3` rejects any unpinned constrained stub with **`E_L3_UNPINNED_AUTO_RESOLVE`**. Run `oven resolve app.oven --write` (or write explicit `import` statements) to pin concrete primitives before L3 certification.

---

## 5. Rich `scenario` Blocks

A `scenario` defines a deterministic, reproducible execution setup for `oven roast`, `oven sweep`, `oven trace`, and `oven bake --level L1`. It supports five complementary input mechanisms:

1. **Exact values (`=`)** — Deterministic KATs and edge cases.
2. **Seeded random draws (`<-$`)** — Reproducible via `[seed = 0x...]`.
3. **Constrained random draws (`<-$ ... where ...`)** — Sample inputs satisfying structural predicates (e.g., fixed intersection size).
4. **Algorithmic input generators (`<- gen(r)` / `yield`)** — Compute structured or adversarial inputs across rounds.
5. **Pinned coin tapes (`Party.coins("label", round = r) = val`)** — Reproduce exact nonce collisions or specific random branches.

| Scenario Clause | Arguments / Syntax | What It Controls |
| :--- | :--- | :--- |
| **`[seed = 0x...]`** | Optional header attribute | Deterministic `ChaCha20Rng` seed (overridable via `--seed <hex\|os>`) |
| **`inputs:`** | `Party.Port = val`, `<-$ dist [where pred]`, `<- gen(r)`, `Party.coins(lbl, round = r) = val` | Supplies party inputs, constrained random draws, generators, or pinned coins |
| **`parties:`** | `C malicious(attack_name), S semi-honest` | Assigns corruption role (`honest`, `semi-honest`, `malicious(hook)`) per party |
| **`attack <name>:`** | `on msg(from = A, round = r) as cap: forward / drop / inject` | Intercepts, modifies, replays, or drops in-flight protocol messages: `forward cap` delivers the captured payload (use `forward (cap + 1)` or another expression to modify it), `drop cap` suppresses delivery, and `inject cap into (to = B, round = r)` schedules a duplicate delivery at a later round |
| **`step`** | `step round 1` or `for r in 2..=4: step round r` | Drives manual or looped protocol execution order |
| **`expect:`** | `no_nonce_reuse`, `abort_on_replay(Party, round = r)`, assertions | Post-conditions checked by `oven roast`, `oven sweep`, and `oven test` |

```oven
fn gen_growing_sets(r: Nat) -> Set(Elem):
  { SHA256(r || i) | i in 0..(r * 8) }

fn stream_inputs(n: Nat):
  for r in 1..=n:
    yield gen_growing_sets(r)

scenario "psica_replay_and_generator" for MultiRound_PSICA(ZKP = SigmaBullets.Default) [seed = 0xC0FFEE]:
  inputs:
    S.InitSet           = { 0x01, 0x02, 0x03 }               // 1. Exact set
    C.QueryRound[1]    <-$ uniform(Set(Elem, 8))             // 2. Seeded random
    C.QueryRound[2..=3] <-$ uniform(Set(Elem, 8))            // 3. Constrained random
                            where |C.QueryRound inter S.InitSet| == 2
    C.QueryRound[4]    <-  gen_growing_sets(4)               // 4. Algorithmic generator
    C.coins("zkp_nonce", round = 2) = 0x0000_0001            // 5. Pinned coin tape

  parties: C malicious(replay_r2), S semi-honest

  attack replay_r2:
    on msg(from = C, round = 2) as cap:
      forward cap
      inject cap into (to = S, round = 3)

  // Mix manual stepping and loop-driven stepping
  step round 1
  for r in 2..=4:
    step round r

  expect: no_nonce_reuse, abort_on_replay(S, round = 3)
```

Execute the scenario, sweep it across 10,000 seeds, or open the interactive time-travel debugger:

```bash
oven roast psi_ca.oven --scenario psica_replay_and_generator
oven sweep psi_ca.oven --runs 10000 --seed 0xC0FFEE
oven trace psi_ca.oven --scenario psica_replay_and_generator --tui
```

---

## 6. Dynamic Cohorts (`cohort`), Mobile Corruption (`threat: Mobile`) & `on_heal:` Hooks

For threshold committees, consensus validators, and proactive secret-sharing protocols where party sets are parameterized and adversaries can move between parties across epochs, `.oven` supports **`cohort`** declarations, **`threat: Mobile(...)`**, and **`on_heal(...)`** hooks:

```oven
protocol ProactiveSS
  threat: Mobile(threshold: 2)
:
  cohort Validators(7, threshold: 2)
  cohort Observers(n)

  round 1:
    Validators:
      share <-$ Z_q

  on_heal(v):
    delta <-$ Z_q
    share = share + delta
```

- **Cohort threshold checks:** `oven check` statically validates every `cohort` declaration, rejecting impossible thresholds with **`E_COHORT_THRESHOLD_EXCEEDS_SIZE`** (when `threshold >= size`) and flagging **`W_COHORT_ZERO_THRESHOLD`** when `threshold == 0`. Cohorts are represented by dedicated `CohortDecl` AST nodes (not encoded handlers) and are propagated into `ProtocolIr.cohorts`.
- **Mobile corruption adequacy (Gate 6):** Declaring `threat: Mobile(...)` without an `on_heal(...):` epoch-refresh / key-resharing hook fails Adequacy Gate 6 with **`E_ADEQ_MOBILE_MISSING_ON_HEAL`** (`◔ UNDERBAKED`). If an `on_heal` hook is present but does not sample fresh randomness (`<-$`) or update/reshare secret state, ProofOven emits **`W_MOBILE_ON_HEAL_NO_REFRESH`**.

---

## 7. Abadi–Needham Static Protocol Lints & Course Specifications

`oven check`, `oven lint`, and `oven bake` automatically run static protocol hygiene lints based on the **Abadi–Needham engineering principles** and CBC-MAC safety rules:

| Diagnostic | Principle / Check | What It Flags |
| :--- | :--- | :--- |
| **`W_AN_ENC_WITHOUT_MAC`** | Principle 5 (Auth + Enc) | Unauthenticated encryption (`AES_CTR`, `AES_CBC`) without a companion MAC (`HMAC_SHA256`) or AEAD (`AES_GCM`, `ChaCha20_Poly1305`) |
| **`W_AN_MISSING_IDENTITY`** | Principles 1 & 3 (Explicitness) | Encrypted or signed protocol message omits explicit sender/responder principal identities |
| **`W_AN_MISSING_FRESHNESS`** | Principle 4 (Freshness) | Session-key distribution or authentication message lacks a fresh nonce or timestamp |
| **`W_CBCMAC_VARLEN`** | Variable-Length CBC-MAC | Raw CBC-MAC applied to variable-length inputs (vulnerable to concatenation/extension forgery; switch to `CMAC_AES` or `HMAC_SHA256`) |

For educational examples or deliberately vulnerable protocols where you want to silence these lints on a specific protocol block, annotate the protocol with **`@allow(abadi_needham)`**.

Explore complete, runnable course and textbook protocol specifications in `tests/phase04/`:
- `tests/phase04/pki_x509_and_openpgp.oven` — Hierarchical X.509 PKI certificate chains vs. OpenPGP Web of Trust.
- `tests/phase04/tls_classic_vs_tls13.oven` — Classic RSA key-transport TLS vs. TLS 1.3 ephemeral ECDHE + HKDF transcript-bound handshake.
- `tests/phase04/needham_schroeder_denning_sacco.oven` — Needham–Schroeder (Lowe's fix) and Denning–Sacco key-distribution protocols with Abadi–Needham lint checks.

## Further Reading

- [Ran Canetti — Universally Composable Security: A New Paradigm for Cryptographic Protocols (ePrint 2000/067)](https://eprint.iacr.org/2000/067)
- [Claus-Peter Schnorr — Efficient Signature Generation by Smart Cards (J. Cryptology, 1991)](https://link.springer.com/article/10.1007/BF00196725)
- [De Cristofaro, Gasti & Tsudik — Fast and Private Computation of Cardinality of Set Intersection (ePrint 2012/210)](https://eprint.iacr.org/2012/210)
- [Evans, Kolesnikov & Rosulek — A Pragmatic Introduction to Secure Multi-Party Computation](https://securecomputation.org/)

Next: [04 — Zero-Knowledge Proofs & Contracts](04-zkp-and-contracts.md).
