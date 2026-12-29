# Reference-Tool Study: CryptoVerif

> **Scope:** Reference study for ProofOven Spec 17 Phase A2 (`specs/17-verified-reliability/orchestrator_prompt.md` §4 A2, §5.4, §7 O4/O12).
> **Founding papers:** Bruno Blanchet, *A Computationally Sound Mechanized Prover for Security Protocols*, IEEE S&P 2006 (DOI `10.1109/SP.2006.1`) & IEEE TDSC 5(4):193–207, 2008 (DOI `10.1109/TDSC.2007.1005`); Bruno Blanchet, *Composition Theorems for CryptoVerif and Application to TLS 1.3*, CSF 2018 (DOI `10.1109/CSF.2018.00010`).

---

## 1. Semantics

CryptoVerif is an **automated (with optional interactive guidance) cryptographic protocol verifier in the computational model** (bitstrings and probabilistic polynomial-time adversaries, rather than Dolev–Yao symbolic terms).

- **Protocols & games:** Written in a **typed probabilistic polynomial-time process calculus** — available in two front-end syntaxes:
  - **Channel front-end (`.cv`):** A computational $\pi$-calculus with replicated processes (`! i <= N`), channels (`in(c, x); ...; out(c, M)`), random bitstring sampling (`new r: T`), immutable/indexed arrays (`x[i]`) recording values across sessions, tables (`insert`/`get`), and `find` expressions for array lookups.
  - **Oracle front-end (`.ocv`):** Imperative oracle-call syntax (`O(x: T) := ... return(...)`), closer to textbook game-playing notation.
- **Adversaries:** Modeled as any **probabilistic polynomial-time (PPT) evaluation context** $C[\cdot]$ interacting with the protocol game via public channels/oracles, parameterized by polynomial session/query bounds (`param N`).
- **Cryptographic primitives & assumptions:** Specified in reusable libraries (e.g., `default.cvl`, `tls-lib.cvl`) as **indistinguishability equivalences (`equiv`)** between a real oracle game and an ideal oracle game with an explicit probability bound function (e.g., `Adv_IND_CPA(time, queries, maxlength)`), or as **collision resistance (`collision`)** statements.
- **Security properties (queries):**
  - **Secrecy (`query secret x`):** Real-or-random indistinguishability of all instances of `x` from independent fresh random values (also `one-session secrecy` / `reachability secrecy`, with optional `public_vars`).
  - **Authentication / correspondence (`query x:T; event(e2(x)) ==> event(e1(x))` and `inj-event(...) ==> inj-event(...)`):** Trace properties bounding the probability that the correspondence fails.
  - **Observational equivalence (`equivalence P1 P2`):** Computational indistinguishability between two games/processes.

---

## 2. Logic / Algorithm

CryptoVerif works by **automated game-hopping (sequences of games)** directly on the process calculus:

- **Starting from the initial game $G_0$**, CryptoVerif applies a sequence of sound **game transformations** $G_0 \xrightarrow{p_1} G_1 \xrightarrow{p_2} \dots \xrightarrow{p_k} G_k$:
  1. **Cryptographic transformations (`crypto`):** Pattern-matches occurrences of a primitive against the LHS of a declared `equiv` assumption and rewrites them to the RHS, accumulating the assumption's concrete probability term $p_i$ (parameterized by query counts, message lengths, and exact context runtime `time(context for game i)`).
  2. **Syntactic / algebraic & cleanup transformations:** `simplify` (fact collection, equality/collision elimination using `collision` axioms and random-value independence), `remove_assign`, `SArename` (single-assignment renaming), `move` (moving `new` bindings), `expand` (pushing `if`/`find`/`let`), `insert` / `insert_event` (shoup-style case splitting / bad-event introduction), `merge_arrays`, `merge_branches`, `global_dep_anal` (global dependency analysis), `use_variable`.
  3. **Query discharge:** Once the game is simplified enough that a secrecy, correspondence, or equivalence query holds directly (syntactically / up to negligible collision probabilities), CryptoVerif proves the query and **sums the exact concrete probability bounds** across all hops along the derivation tree.
- **Random Oracle Model (ROM) & oracle handling:**
  - Hash functions are modeled via `expand ROM_hash(...)` / `equiv` macros in `default.cvl` as stateful lookup tables (`find` over past queries, returning a fresh random value on new inputs and the cached value on repeated inputs). CryptoVerif's `simplify` and `find` reasoning naturally handles ROM programming, collision elimination, and lazy/eager table lookups.
- **Automatic vs. Interactive mode:**
  - **Automatic mode (default):** Uses a built-in proof-search strategy with **backtracking** and priority heuristics (`autoSArename`, `move`, `crypto`, `simplify`) to find a proof sequence automatically. Works push-button on small-to-medium protocols and schemes (e.g., Encrypt-then-MAC, signed DH, Needham–Schroeder variants).
  - **Interactive / guided mode (`proof { ... }`):** For large real-world protocols (TLS 1.3, WireGuard, HPKE, Signal/PQXDH, ARINC 823), users supply explicit transformation commands (`proof { crypto ...; simplify; insert ...; auto }`) or interactively step via `-in` / interactive prompt.

---

## 3. Trusted Base & Soundness Argument

- **TCB:** CryptoVerif has **no independent proof kernel** (unlike Lean/Coq/Isabelle). Its TCB consists of:
  1. The entire CryptoVerif OCaml implementation (~tens of thousands of LOC): parser, type checker, array/dependency/fact-collection analyzers, all game transformation engines, probability/time bound calculator, and query checkers.
  2. The cryptographic assumption library (`default.cvl` and any custom `.cvl` `equiv`/`collision` axioms) — **a flawed `equiv` axiom immediately yields unsound proofs**.
  3. The translator from ProofOven `.oven` to `.cv` / `.ocv` (for ProofOven's adapter).
- **Soundness argument:** Extensive pen-and-paper proofs by Bruno Blanchet (TDSC 2008; CSF 2018; long technical reports) prove that each syntactic and cryptographic game transformation preserves computational indistinguishability up to its computed probability bound, and that composition theorems hold soundly. However, the OCaml implementation itself is not formally verified.

---

## 4. Expressibility & Limits

| Dimension | Capability in CryptoVerif | Key Limitations |
|---|---|---|
| **Equational theories** | Supports algebraic equations declared via `equation` (e.g., Diffie–Hellman `exp(exp(g, x), y) = exp(exp(g, y), x)`, XOR, group/prime-order and Curve25519 subgroup models in `default.cvl` / HPKE / WireGuard). | Only equational theories supported by CryptoVerif's specialized unification/simplification/DH handlers; arbitrary user algebraic theories are much harder than in interactive ITPs. |
| **State & sessions** | Bounded-session arrays (`! i <= N`), tables (`insert`/`get`), mutable-like state via `find` over array indices, dynamic compromise patterns. | **No general unbounded loops** or arbitrary mutable heap state (protocols must have statically bounded control flow per session, though session count $N$ is symbolic). |
| **Equivalence properties** | First-class computational indistinguishability (`equivalence P1 P2`, `query secret`, real-or-random). | No general simulation-based UC framework (though Blanchet CSF 2018 adds modular composition theorems used for TLS 1.3). |
| **Probabilities** | **Exact concrete probability bounds** as symbolic formulas in session counts $N$, query counts, message lengths (`maxlength`), and primitive advantage functions (`Adv(...)`), plus exact runtime bounds (`RESULT time(...)`). | Does **not** find concrete attacks or counterexamples! When a protocol is broken, CryptoVerif simply outputs `RESULT Could not prove ...` (never `falsified` / `BURNT`). |
| **Quantum / QROM** | Supports **post-quantum (QPT adversary)** security proofs when all used `equiv` assumptions are post-quantum sound (e.g., PQ-KEMs, PRF/symmetric assumptions, hybrid TLS/SSH/PQXDH). | **Vanilla CryptoVerif does NOT natively support programmable QROM** (superposition queries, O2H, compressed oracles), because classical `find`-based ROM recording inspects classical query lists. |

---

## 5. Exact Verbatim Status Strings & Failure / Uncertainty Reporting

> **Version reference:** CryptoVerif 2.05–2.10 (Bruno Blanchet, Inria).
> **Verification caveat:** Exact strings below are verified from CryptoVerif 2.05–2.10 documentation and published run logs; **Phase C MUST capture live outputs from the pinned CryptoVerif binary** to unit-test ProofOven's parser (§1.1).

| Condition | Exact Verbatim CryptoVerif Output | Exit Code | ProofOven Mapping (§1.1) |
|---|---|---|---|
| Secrecy proved | `RESULT Proved secrecy of <var> up to probability <P>` *(with optional `with public variables ...`)* | `0` | `PROVED` with concrete bound `<P>` |
| One-session secrecy proved | `RESULT Proved one-session secrecy of <var> up to probability <P>` | `0` | `PROVED` with concrete bound `<P>` |
| Correspondence proved | `RESULT Proved <correspondence_formula> up to probability <P>` (e.g., `RESULT Proved event(Bad) ==> false up to probability p`, `inj-event(...) ==> inj-event(...)`) | `0` | `PROVED` with concrete bound `<P>` |
| Equivalence proved | `RESULT Proved indistinguishability between game <N> and game <M> up to probability <P>` / `RESULT Proved indistinguishability from the initial game up to probability <P>` / `RESULT Proved indistinguishability from the final game` | `0` | `PROVED` with concrete bound `<P>` |
| All queries proved (footer) | `All queries proved. <t>s (user <u>s + system <s>s), max rss <K>K` | `0` | Summary confirmation (per-obligation lines still required per §1.1!) |
| Any query NOT proved | `RESULT Could not prove secrecy of <var>` / `RESULT Could not prove one-session secrecy of <var>` / `RESULT Could not prove <correspondence_formula>` / `RESULT Could not prove indistinguishability` | **`0`** (!) | **`UNKNOWN(NO-PROOF)`** — NEVER `PROVED` and NEVER `BURNT` |
| Runtime bound report | `RESULT time(context for game <N>) = ...` | `0` | Metadata attached to the proved concrete bound |
| Syntax / typing / fatal error | `Error: syntax error` (or `Error: ...` with file/line/col) | non-zero (`2`) | `MODEL-ILLFORMED` or adapter error |
| Process timeout / OOM | Killed by adapter timeout / memory cap | non-zero | `UNKNOWN(INCONCLUSIVE(timeout))` |

**Critical pitfall:** CryptoVerif exits with **exit code `0`** even when queries print `RESULT Could not prove ...`! ProofOven's adapter MUST parse every `RESULT` line per obligation, verify that the set of parsed `RESULT` lines matches the exact set of emitted queries 1-to-1, and reject missing/unparsed queries (fail closed).

---

## 6. Known Soundness / Diagnostic Bugs & Required ProofOven Adapter Guards

### Known CryptoVerif Soundness Bugs & Caveats

1. **`improvedFactCollection = true` Soundness Bug (fixed in CryptoVerif 2.10, documented in official `CHANGES`):**
   - *Mechanism:* Enabling the experimental/non-default option `set improvedFactCollection = true.` could derive unsound facts during game simplification, allowing invalid proofs.
2. **Historical `remove_assign` / `SArename` / Variable-Scoping & Fact-Collection Edge Cases (versions 2.05–2.08):**
   - *Mechanism:* Over-approximate optimizations around variable scoping and array-index collisions during `remove_assign` and `SArename` required tightening across 2.05–2.08 releases.
3. **Unchecked Custom `equiv` / `collision` Axioms:**
   - CryptoVerif does **not** check whether a user-declared `equiv` or `collision` is cryptographically true or even consistent! A malformed `equiv` (e.g., omitting a fresh-key condition or mis-stating a DH group property) silently yields `RESULT Proved ... up to probability 0`.
4. **Vacuity / Unreachable Events:**
   - A correspondence `event(B(x)) ==> event(A(x))` is **trivially proved** (`up to probability 0`) if `event(B(x))` is unreachable due to a modeling bug (e.g., type/pattern mismatch in `in`/`let` or dead branch). CryptoVerif does not automatically fail on unreachable events unless a reachability sanity query (e.g., checking that `event(B(x)) ==> false` is *not* proved) is explicitly run.
5. **No Attack Finding:**
   - `RESULT Could not prove ...` conflates genuine protocol breaks with incomplete heuristics or missing `proof { ... }` hints; it must never be reported as `BURNT`.

### Required ProofOven Adapter Guards

1. **Pin CryptoVerif ≥ 2.10** (containing the `improvedFactCollection` fix) and **forbid non-default/experimental `set` flags** (specifically never emit `set improvedFactCollection = true.` unless pinned to ≥ 2.10 and validated under O12 configuration invariance).
2. **Closed Assumption Library (`default.cvl` + Audited `std.assump` Only):**
   - Never allow unreviewed user-supplied raw `equiv` or `collision` axioms to produce `PROVED`; every emitted CryptoVerif assumption must map from an audited, catalogued `std.assump` entry whose `.cvl` encoding is human-reviewed (O11) and digest-recorded.
3. **Mandatory Vacuity / Reachability Sanity Queries (O12):**
   - For every generated correspondence `event(B) ==> event(A)` or secrecy query, run a companion sanity check verifying that the protocol completes and that `event(B) ==> false` is **NOT** proved (otherwise flag `MODEL-ILLFORMED`).
4. **Strict Per-Obligation Parser & Fail-Closed Handling:**
   - Parse every `RESULT Proved ...` and `RESULT Could not prove ...` line, match every obligation 1-to-1 against emitted queries, record the exact probability expression `P` and `RESULT time(...)`, and fail closed (`UNKNOWN`) on any unmatched, truncated, or unparseable output — ignoring exit code `0` alone.
5. **Configuration Invariance & Equivalence Symmetry (O12):**
   - Test swapping `equivalence P1 P2` to `equivalence P2 P1`, and verify that tactic/search settings do not flip a definite verdict.

---

## 7. Standard Benchmarks, Upstream Suites & Licenses

- **License:** **CeCILL-B** (French BSD-like permissive free software license, compatible with BSD/MIT; allows external-process invocation and non-copyleft distribution, with attribution). Per §5.4, ProofOven invokes `cryptoverif` strictly as a separate external process installed by the user/CI and never vendors upstream code.
- **Upstream `examples/` regression & benchmark suite:**
  - **`examples/basic/`** *(highest priority for automated differential benchmarks):*
    - `enc-then-MAC-IND-CPA.ocv`, `enc-then-MAC-INT_CTXT.ocv` (Encrypt-then-MAC)
    - `signedDH.pcv`, `signedDH-forward-secrecy.cv` (Signed Diffie–Hellman)
    - `pfdh.cv` (Partial-Domain Hash signatures)
    - `needham-schroeder-pkcorrAuth.pcv` (Needham–Schroeder public-key variants)
  - **`examples/tls13/`:** `tls-lib.cvl`, `tls-primitives.cvl`, `KeySchedule1–3.cv`, `HKDFexpand.cv`, `tls13-core-InitialHandshake.cv`, `tls13-core-PSKandPSKDHE-NoCorruption.cv`, `tls13-core-PSKDHE-CorruptPSK.cv`.
  - **`examples/hpke/`:** `hpke.m4.cv`, DHKEM / Auth / PSK / insider-CCA RFC 9180 models (prime-order curves + Curve25519).
  - **`examples/wireguard/`:** `WG.25519.psk_dyn.m4.cv`, `WG.25519.AB-BA.replay_prot.cv`.
  - **`examples/arinc823/`:** `arinc823prim.cvl`, shared-key and public-key authentication & key secrecy models, `lemmaEnc.ocv`.
  - **`examples/kerberos/`**, **`examples/ssh/`**, and **`examples/textsecure/`** (Signal/X3DH lineage).

*Reusable differential subset:* `examples/basic/` (Encrypt-then-MAC, Signed DH, PFDH, Needham–Schroeder) maps directly to ProofOven's computational scheme and protocol benchmarks for O4 differential testing!

---

## 8. Exact Recommendation for ProofOven

- **Role (`REFERENCE` candidate on its automatic computational fragment, §5.4):**
  - Per §5.4, ProofOven's **primary computational default** is ProofOven's **V3 Lean kernel** (`KERNEL`), with **CryptoVerif as an optional `REFERENCE` cross-check engine** on the shared automatic computational fragment (schemes like Encrypt-then-MAC, symmetric/asymmetric compositions, and bounded-session computational protocols like Signed DH / authenticated key exchange).
  - On interactive-only CryptoVerif models (full TLS 1.3, WireGuard, HPKE), do **not** attempt push-button auto-proving; either report `UNKNOWN(NO-PROOF)` when automatic mode returns `RESULT Could not prove ...` or offer `oven export --target cryptoverif` so cryptographers can attach manual `proof { ... }` scripts.
- **What ProofOven should TRANSLATE TO:**
  - Build a minimal, audited translator from ProofOven's typed computational IR (bounded-session protocols & game-based scheme claims using catalogued `std.assump` primitives) to CryptoVerif's `.ocv` / `.cv` syntax, keeping the generated file and its SHA-256 digest with every `PROVED` result (§1, §5.4).
- **What ProofOven should ADOPT conceptually:**
  1. **Concrete runtime-aware advantage bounds (`RESULT time(...)` + `up to probability P`):** CryptoVerif's discipline of reporting both the concrete advantage expression `P` *and* the exact reduction runtime overhead `time(context)` is a strong model for ProofOven's bound algebra and `BURNT-WEAK` / concrete-security reporting.
  2. **Strict distinction between `PROVED` and `UNKNOWN(NO-PROOF)`:** Never turn `Could not prove` into an attack claim; pair CryptoVerif with ProofOven's independent attack-replay verifier (`O2`/`O3`) when looking for `BURNT` witnesses.
  3. **O4/O12 Differential Validation:** Cross-check ProofOven's `CoreV3` Lean kernel against CryptoVerif on shared `examples/basic/` benchmarks (e.g., Encrypt-then-MAC IND-CPA/INT-CTXT, Signed DH, ElGamal) and fail CI on any definite disagreement (`ENGINE-DISAGREEMENT`).
