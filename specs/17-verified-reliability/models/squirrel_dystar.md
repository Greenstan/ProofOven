# Reference Tool Study: Squirrel Prover and DY* (Dolev-Yao Star)

This document covers two specialized reference tools that sit at the boundaries of symbolic protocol verification:
- **Part I — Squirrel Prover:** Interactive computational-model protocol proof assistant based on the Computationally Complete Symbolic Attacker (CCSA) / higher-order Bana–Comon logic.
- **Part II — DY\* (Dolev-Yao Star):** Modular symbolic protocol verification framework embedded in **F\*** for executable protocol implementations.

---

# Part I: Squirrel Prover

- **Upstream repository:** `https://github.com/squirrel-prover/squirrel-prover` (documentation & tutorials: `https://squirrel-prover.github.io/`).
- **License:** **MIT License** (permissive; compatible with MIT-licensed ProofOven, though ProofOven still invokes external tools as subprocesses and never copies upstream code without explicit user approval).
- **Primary references verified:**
  - David Baelde, Stéphanie Delaune, Charlie Jacomme, Adrien Koutsos, Solène Moreau, *An Interactive Prover for Protocol Verification in the Computational Model*, IEEE S&P 2021.
  - David Baelde, Stéphanie Delaune, Adrien Koutsos, Clément Moreau, *Cracking the Foundations of Squirrel* / higher-order probabilistic meta-logic extensions (CCS / CSF / HAL publications, 2022–2024).
  - Post-quantum Squirrel extensions: early PQ-Squirrel (2022) and the embedded post-quantum higher-order meta-logic extension for quantum values / KEM combiners / hybrid key exchange (reported for CCS 2026).

---

## 1. Semantics (Squirrel)

Unlike pure Dolev–Yao tools (Tamarin, ProVerif), **Squirrel's semantics is computational** (probabilistic polynomial-time, PPT), while its proof syntax looks symbolic:

- **Protocol:** A stateful applied-$\pi$-like system with indexed replicated sessions (`!_i`), processes (`in`, `out`, `if ... then ... else ...`, `new`), mutable memory cells/arrays (`mutable state(i) = ...`), and cryptographic primitives declared with computational assumptions (e.g., `hash`, `senc`/`sdec`, `aenc`/`adec`, `sign`/`verify`, `mac`, DH groups).
- **Adversary (CCSA — Computationally Complete Symbolic Attacker):** Rather than restricting the adversary to a fixed Dolev–Yao deduction algebra, Squirrel quantifies over **all probabilistic polynomial-time (PPT) Turing machines** interacting with the protocol oracle. The adversary is constrained *only* by computational indistinguishability axioms corresponding to standard cryptographic assumptions (PRF, EUF-CMA, INT-CTXT, IND-CPA, IND-CCA, DDH, collision resistance, ROM).
- **State & Trace:** A protocol execution yields a distribution over concrete execution traces indexed by timestamp terms (`@tau`), storing memory-cell snapshots, protocol outputs, and the adversary's view (the frame `frame@tau`).
- **Properties:** Two primary judgment forms in Squirrel's higher-order probabilistic logic:
  - **Reachability (`reach` / trace formulas):** Holds if the probability of a trace violating the formula is **negligible** in the security parameter $\eta$ (asymptotic computational security).
  - **Equivalence (`equiv` / bi-systems using `diff(M1, M2)`):** Holds if the distributions of adversary views of the left and right systems are **computationally indistinguishable** (negligible distinguishing advantage for every PPT adversary).

---

## 2. Logic and Verification Algorithm (Squirrel)

- **Foundation:** Higher-order probabilistic logic extending **Bana–Comon (BC) logic** (the CCSA paradigm). Instead of proving game hops over imperative probabilistic programs (EasyCrypt) or applying automated syntactic game transformations (CryptoVerif), Squirrel provides a sequent calculus of **symbolic-style axioms and rules whose soundness is proved directly in the computational PPT model**.
- **Interactive tactic-driven proof construction:**
  - Users write `.sp` files defining primitives, assumptions, processes, and `lemma` / `global lemma` / `equiv` goals, then discharge them interactively (`Proof. ... Qed.`) using tactics:
    - Structural & temporal reasoning: `intro`, `case`, `induction`, `expand`, `simpl`, `rewrite`, `depends`, `fresh`, `constseq`.
    - Cryptographic reduction tactics: `crypto` / specialized rules (`euf`, `prf`, `intctxt`, `cca1`, `ddh`, `enckp`, `xor`, etc.) that automatically check side conditions (freshness, non-reuse, oracle usage) and discharge goals via computational assumptions.
    - Automated backends: `auto` and SMT solver dispatch (e.g., CVC5 / Z3) for first-order / equational side conditions.
- **No automated attack finder:** Squirrel is an interactive theorem prover; it does **not** automatically search for counterexample traces or attacks.

---

## 3. Trusted Base and Soundness (Squirrel)

- **What is in Squirrel's TCB:**
  1. **OCaml implementation of Squirrel** (parser, typechecker, tactic engine, side-condition checkers for cryptographic axioms, and macro/frame expansion).
  2. **External SMT solvers** (e.g., Z3 / CVC5) when SMT-backed tactics are invoked.
  3. **Built-in & user-declared cryptographic assumptions (`axiom`)** and any `admit`ted subgoals.
- **Soundness:**
  - The soundness of the core BC / higher-order meta-logic rules and cryptographic axioms against the standard PPT computational model is proved on **pen and paper** (IEEE S&P 2021 and follow-up meta-logic papers).
  - **Not machine-checked in Coq/Lean** (no independent proof-certificate kernel).
  - **Asymptotic, not concrete:** Squirrel proves *negligible* advantage in $\eta$, without emitting concrete polynomial bounds $q^2 / 2^\lambda$ (contrast with CryptoVerif and ProofOven's V3 kernel).

---

## 4. Expressibility and Limits (Squirrel)

| Capability | Squirrel Support | Limits / Caveats |
|---|---|---|
| **Equational theories & crypto primitives** | User-declared primitives + computational axioms: symmetric/asymmetric encryption (IND-CPA/CCA, INT-CTXT), MACs/signatures (EUF-CMA), PRFs, hashes (CRHF/ROM), DDH, XOR. | Must use **cryptographic axioms** whose side conditions match the protocol; arbitrary algebraic equations (like subterm-convergent rewrites or bilinear pairings) require manual axiom justification. |
| **Mutable state & loops** | **Strong.** Mutable memory cells (`mutable`), arrays, indexed replications, and induction over timestamps (handles YubiKey, LAK, Basic Hash, stateful RFID, etc.). | Proofs are **manual/interactive** (hundreds of lines of tactic scripts for non-trivial protocols); not push-button. |
| **Trace vs. observational equivalence** | Both **reachability** (authentication, secrecy) and **computational indistinguishability (`equiv`)** (unlinkability, privacy, strong secrecy, ballot privacy). | Equivalence proofs are considerably easier than in raw EasyCrypt for protocol-style state machines, but still require expert tactic engineering. |
| **Probabilities & concrete bounds** | **Asymptotic computational security only** (negligible in $\eta$). | Does **not** compute concrete advantage bounds or bit-security estimates. |
| **Quantum / post-quantum** | **Emerging research support:** PQ-Squirrel (2022) and newer embedded post-quantum meta-logic (reported for CCS 2026) model PQTM adversaries, quantum values, KEM combiners, and hybrid key exchange. | Early PQ-Squirrel lacked native QROM/quantum-value terms; the newer embedded PQ extension is cutting-edge research and not yet a mature pinned default engine. |

---

## 5. Exact Verbatim Status Strings & Exit / Reporting Semantics (Squirrel)

From Squirrel's CLI (`squirrel <file>.sp`) and Proof General / interactive output (`squirrel-prover.github.io`):

- **Goal proved (interactive / batch trace output, verbatim):**
  ```text
  Goal <name> is proved. Exiting proof mode.
  ```
- **Incomplete / skipped proofs:**
  - `admit` tactic / `Admitted.` / `Abort.` bypasses proof checking without discharging the proof obligation.
  - **Critical hazard:** Just like Coq/Lean/EasyCrypt, a file containing `admit` or custom `axiom`s may still run to completion with exit code `0` unless explicitly rejected!
- **Errors & exit codes:**
  - Tactic failures, type errors, or parse errors print an error diagnostic and abort checking with a non-zero exit code (`UNVERIFIED` exact verbatim error prefix strings and batch-mode summary format across Squirrel versions — must be captured from a pinned `squirrel` binary before any adapter is built).

| Observed Condition | ProofOven §1.1 Mapping |
|---|---|
| Batch check exits `0`, every goal ends in `Qed.` (`Goal <name> is proved.`), **zero** `admit`/`Admitted`/`Abort`, **zero** uncatalogued `axiom`s | `PROVED` (asymptotic computational model; bound = `negligible`, not concrete) |
| Any `admit` / `Admitted` / uncatalogued `axiom` present | `UNKNOWN(ADMITTED(listed))` |
| `Abort.`, tactic failure, parse error, or non-zero exit | `UNKNOWN(NO-PROOF)` or `MODEL-ILLFORMED` |
| Process timeout / SMT timeout | `UNKNOWN(INCONCLUSIVE(timeout))` |

---

## 6. Known Soundness & Diagnostic Pitfalls and Required Adapter Guards (Squirrel)

- **S1 — Silent `admit` / `Admitted` / `axiom` loopholes:** Squirrel allows `admit` (e.g., to skip polynomial-time side-conditions or unfinished subgoals) and user-defined `axiom`s.
  - *Guard:* If ProofOven ever adds a Squirrel export/check adapter, statically forbid `admit`, `Admitted`, `Abort`, and uncatalogued `axiom`s in the parsed AST (not mere regex grep, and check included files), mapping any occurrence to `ADMITTED(listed)`.
- **S2 — Interactive-only (no push-button automation or attack finding):** Squirrel cannot serve as a push-button default engine or refutation oracle.
  - *Guard:* Never register Squirrel as an automatic default engine; treat it strictly as an optional interactive export target (like EasyCrypt).
- **S3 — Asymptotic-only semantics vs. concrete bounds:** Squirrel proves negligible advantage, not concrete security levels ($2^{-\lambda}$).
  - *Guard:* Never extract concrete bit-security numbers or `MEETS TARGET` verdicts from a Squirrel proof; explicitly tag any Squirrel verdict as `asymptotic-computational (CCSA)`.
- **S4 — Evolving meta-logic & PQ-Squirrel maturity:** Foundational refinements (meta-logic overhaul, SMT side-condition integration, post-quantum extensions) mean behavior can shift across commits.
  - *Guard:* Pin exact commit/release hash and run O12 sanity checks if integrated.

---

## 7. Standard Benchmarks & Upstream Examples (Squirrel)

Squirrel's repository (`squirrel-prover/squirrel-prover`, **MIT License**) includes `examples/` and `case-studies/`:
- `basic-hash.sp` (RFID authentication & unlinkability)
- `private-authentication.sp` (Abadi–Fournet private authentication)
- `lak.sp` (LAK stateful RFID protocol)
- `yubikey.sp` (YubiKey stateful counter protocol)
- `signed-ddh.sp` (Signed Diffie–Hellman key exchange)
- `mw.sp`, `hash-lock.sp`, `feldhofer.sp`, voting/privacy and KEM-combiner case studies.

**License note:** MIT-licensed, so metadata and clean-room inspired benchmarks have no copyleft barrier, though ProofOven should still author clean-room `.oven` specifications from the underlying papers rather than copying `.sp` scripts.

---

## 8. Adoption & Translation Recommendation (Squirrel)

- **Do NOT adopt Squirrel as a default Phase D engine** (Spec 17 §5.4: default symbolic engines are Tamarin + ProVerif; default computational engine is ProofOven's Lean-checked V3 kernel + optional CryptoVerif/EasyCrypt).
- **What to adopt from Squirrel's design:**
  - Its **CCSA model boundary clarity**: clearly distinguish symbolic Dolev–Yao (Tamarin/ProVerif), asymptotic computational CCSA (Squirrel), and concrete computational game-hopping (ProofOven V3 / CryptoVerif / EasyCrypt).
  - Potentially add a future optional `.oven` → `.sp` export target for stateful protocols needing computational unlinkability/equivalence proofs where Tamarin/ProVerif are only symbolic and CryptoVerif struggles with mutable state.

---
---

# Part II: DY* (Dolev-Yao Star)

- **Upstream repositories:**
  - Original DY\*: `https://github.com/REPROSEC/dolev-yao-star`
  - Extrinsic DY\* (DY\*v2): `https://github.com/REPROSEC/dolev-yao-star-extrinsic` (plus `dolev-yao-star-communication-layer-examples` and Comparse).
- **License:** **Mozilla Public License 2.0 (`MPL-2.0`)** on `REPROSEC/dolev-yao-star` (weak file-level copyleft; note also F\* itself is Apache-2.0). Never copy upstream MPL-2.0 source files into MIT-licensed ProofOven; invoke `fstar.exe` externally if ever used.
- **Primary references verified:**
  - Karthikeyan Bhargavan, Abhishek Bichhawat, Quoc Huy Do, Pedram Hosseyni, Ralf Küsters, Guido Schmitz, Tim Würtele, *DY\*: A Modular Symbolic Verification Framework for Executable Cryptographic Protocol Code*, IEEE EuroS&P 2021.
  - Théophile Wallez, Jonathan Protzenko, Benjamin Beurdouche, Karthikeyan Bhargavan, *TreeSync: Authenticated Group Management for Messaging Layer Security*, USENIX Security 2023.
  - Théophile Wallez, Jonathan Protzenko, Karthikeyan Bhargavan, *Comparse: Provably Secure Formats for Cryptographic Protocols*, ACM CCS 2023.
  - Théophile Wallez, *DY\* Unchained: Now with Composable Security Proofs and Precise Compromise Scenarios*, IEEE S&P (extrinsic DY\* architecture).

---

## 1. Semantics (DY*)

DY\* is a **library and methodology inside the F\* dependently typed programming language** for verifying **executable** protocol implementations in a symbolic Dolev–Yao model:

- **Protocol:** Ordinary executable F\* code written over a monadic trace API (`send`, `recv`, `new_bytes` / `gen`, `set_state`/`get_state`, `trigger_event`, cryptographic APIs, and `Comparse` binary message serialization/parsing). The same F\* code can be extracted to OCaml (or Low\*/C via KaRaMeL) and executed on a real network.
- **State & Trace:** A global append-only execution **trace** (`trace`) recording all protocol and attacker entries: generated secrets/nonces (with usage metadata), network messages sent/received, principal state updates (versioned per principal/session), logged security events, and principal/session corruption events.
- **Adversary (Dolev–Yao):** Any untrusted F\* function interacting with the protocol through a restricted attacker interface (`attacker_mod`): can read any network message on the trace, inject any message derivable from public values and messages on the trace via symbolic crypto operations (pairing, encryption, signing, hashing, DH), and corrupt principals/sessions (logging corruption events on the trace).
- **Properties:** Arbitrary F\* refinement-type / dependent-logic predicates over all reachable traces (`trace_invariant` / `valid_trace`), including secrecy (`is_knowable_by` / label lattice), forward secrecy, post-compromise security (PCS), injective/non-injective authentication, and application-specific state invariants (e.g., MLS TreeSync group integrity).

---

## 2. Logic and Verification Algorithm (DY*)

- **Type-based + trace-based hybrid verification in F\*:**
  - **Label & usage lattice:** Every secret/key carries a symbolic **label** (who may learn it, e.g., `P(A)`, `Join(L1, L2)`, `Public`) and **usage** (AEAD key, signing key, DH key, nonce), combined with a `can_flow tr l1 l2` preorder that accounts for dynamic compromises recorded in trace `tr` (enabling modular FS and PCS proofs).
  - **Inductive global trace invariant:** Users define a global predicate `valid_trace tr` (intrinsic in original DY\*, modularly **extrinsic** in `dolev-yao-star-extrinsic` / *DY\* Unchained*) and prove in F\* that every protocol step preserves `valid_trace` and that the attacker interface preserves `valid_trace` (proved once generically in the DY\* core library!).
  - **Verification engine:** F\* computes weakest-precondition verification conditions (VCs) from dependent types, lemmas, and refinement types, and discharges them via the **Z3 SMT solver** (plus optional F\* tactic proofs).
  - **No automated attack finder:** Like Squirrel, DY\* is a deductive proof framework; a failed Z3 VC yields an F\* type/assertion error, not a concrete attack trace.

---

## 3. Trusted Base and Soundness (DY*)

- **What is in DY\*'s TCB:**
  1. **F\* compiler & typechecker** (`fstar.exe`, OCaml) + **Z3 SMT solver** (unverified SMT proof discharge; F\* does not produce Lean/Coq proof terms).
  2. **DY\* core symbolic crypto & trace model** (`CryptoLib` / `GlobalRuntimeLib` / attacker API): models cryptographic primitives symbolically as algebraic data types; if extracted to real code, the **gap between symbolic crypto ADT and real byte-level crypto implementations** (e.g., HACL\*) is trusted (not computationally proved!).
  3. **Extraction pipeline** (F\* → OCaml / KaRaMeL → C) and runtime I/O shims (when executing extracted code).
  4. **Any `admit()`, `assume`, `--admit_smt_queries true`, or `--lax` flags** used during verification.
- **Soundness:**
  - The core *attacker theorem* ("any attacker interacting only through the attacker API preserves the global trace invariant and cannot learn secrets whose labels do not flow to `Public`") is **machine-checked inside F\*** itself!
  - However, soundness is strictly **symbolic** (Dolev–Yao); byte-level parsing bugs are mitigated via `Comparse` (proven unambiguous serialization/deserialization in F\*), eliminating a large class of format-confusion flaws between symbolic models and wire formats.

---

## 4. Expressibility and Limits (DY*)

| Capability | DY\* Support | Limits / Caveats |
|---|---|---|
| **Equational theories** | Symbolic ADTs + F\* lemmas/predicates for symmetric/asymmetric encryption, signatures, MACs, AEAD, hashes, KDFs, and basic DH commutativity. | **No built-in AC unification** (no automatic full abelian-group DH or full AC XOR solver); algebraic equalities must be encoded manually in F\* with SMT triggers/lemmas (which easily destabilize Z3). |
| **Mutable state & loops** | **Arbitrary executable F\* programs**: complex data structures (ratchet trees, X.509/ACME state machines, Signal Double Ratchet), unbounded loops, unbounded sessions, fine-grained dynamic compromise (FS & PCS). | Requires heavy **manual invariant & proof engineering** in F\* (thousands of lines of proof annotations and Z3 lemma hints). |
| **Trace vs. observational equivalence** | **Trace properties only** (secrecy, authentication, state invariants, FS, PCS). | **No observational / diff-equivalence** support (cannot prove unlinkability or privacy via biprocesses). |
| **Probabilities & concrete bounds** | **None.** Purely symbolic Dolev–Yao model. | Cannot prove computational reductions or concrete advantage bounds. |
| **Quantum / post-quantum** | **No native quantum model.** PQ primitives (e.g., PQ-KEMs in MLS) can be modeled symbolically only. | Model gap for quantum-specific properties. |

---

## 5. Exact Verbatim Status Strings & Exit / Reporting Semantics (DY* via F*)

DY\* verification is executed via `fstar.exe` (typically driven by `Makefile`). From F\*'s CLI documentation and standard output:

- **Verified module (verbatim):**
  ```text
  Verified module: <ModuleName>
  All verification conditions discharged successfully
  ```
  Process exit code: `0`.
- **Verification / type error:** Prints error diagnostics with code (e.g., `(Error <NNN>) ...` at `<file>(<line>,<col>-<line>,<col>)`) and exits with a **non-zero exit code** (`1`).
- **Z3 timeout / rlimit exceeded:** Reported as an F\* assertion/SMT failure error (e.g., `Assertion failed` / resource limit exceeded — exact wording depends on F\* version, `UNVERIFIED` exact string across pinned F\* versions until locally captured) with non-zero exit code.
- **CRITICAL SOUNDNESS PITFALL — `admit()` and `--admit_smt_queries true`:**
  - `fstar.exe` **still prints `All verification conditions discharged successfully` and exits `0`** when a module contains `admit()`, `assume val`, or is run with `--admit_smt_queries true` / `--lax`!
  - Strict verification requires passing `--admit_smt_queries false` (default) AND auditing for `admit` / `assume` / `--lax` (via F\*'s warning-as-error flags `--warn_error` and AST/source scanning).

| Observed `fstar.exe` Output | ProofOven §1.1 Mapping |
|---|---|
| Exit `0` + `All verification conditions discharged successfully` + **zero** `admit`/`assume`/`--lax`/`--admit_smt_queries true` | `PROVED` (symbolic DY\* trace model) |
| Exit `0` but contains `admit`, `assume`, or `--admit_smt_queries true` | `UNKNOWN(ADMITTED(listed))` |
| Non-zero exit with Z3 rlimit/timeout diagnostic | `UNKNOWN(INCONCLUSIVE(timeout | budget))` |
| Non-zero exit with assertion/type/syntax error | `UNKNOWN(NO-PROOF)` or `MODEL-ILLFORMED` |

---

## 6. Known Soundness & Diagnostic Pitfalls and Required Adapter Guards (DY*)

- **D1 — Silent `admit()` / `assume` / `--admit_smt_queries true` passing with exit code `0`:**
  - *Guard:* Always reject `--admit_smt_queries true` and `--lax`, enforce strict `--warn_error`, and audit every verified module (and its transitive dependencies) for `admit` / `assume` declarations.
- **D2 — Z3 solver flakiness & `rlimit` sensitivity:** F\* + Z3 proofs are famously sensitive to Z3 version, quantifier-instantiation triggers, and `z3rlimit`, causing proofs to fail non-deterministically across environments.
  - *Guard:* Pin exact F\* and Z3 versions; map `rlimit` failures strictly to `UNKNOWN(INCONCLUSIVE(budget))`.
- **D3 — Symbolic-to-executable gap:** Even though DY\* verifies executable F\* code, the security proof still assumes symbolic (idealized) cryptography, not computational soundness of the linked byte-level crypto library.
  - *Guard:* Explicitly state `Model: Symbolic (Dolev-Yao)` in every verdict; never conflate DY\* symbolic proofs with computational proofs.
- **D4 — No counterexample generation:** Failed VCs do not produce attack traces.
  - *Guard:* Never map an F\* verification failure to `BURNT`; always map to `UNKNOWN(NO-PROOF)`.

---

## 7. Standard Benchmarks & Upstream Examples (DY*)

Under the `REPROSEC` GitHub organization (**MPL-2.0**):
- **`REPROSEC/dolev-yao-star`**: Signal protocol (X3DH + Double Ratchet with FS & PCS), ACME (Let's Encrypt certificate issuance), Needham–Schroeder–Lowe, ISO/IEC 9798, OAuth 2.0 / OIDC case studies.
- **`REPROSEC/dolev-yao-star-extrinsic`** & **`dolev-yao-star-communication-layer-examples`**: Composable extrinsic-invariant proofs, communication-layer examples, and (with Comparse) MLS **TreeSync** / **TreeKEM** components.

**License note:** `MPL-2.0` is file-level copyleft. Do **not** copy upstream `.fst`/`.fsti` files into MIT-licensed ProofOven; use the published protocol designs (NSL, Signal core, ACME core) as clean-room `.oven` benchmark inspirations only.

---

## 8. Adoption & Translation Recommendation (DY*)

- **Do NOT adopt DY\* as a default Phase D engine:** DY\* is a manual, interactive F\* proof framework requiring human-written trace invariants and Z3 lemma hints, not an automated reference engine.
- **What ProofOven should adopt conceptually from DY\*:**
  1. **Machine-checked attacker theorem architecture:** DY\*'s pattern of proving the Dolev–Yao attacker invariant *once inside a proof assistant* (F\* in DY\*, **Lean 4** in ProofOven) is an excellent blueprint for eventually proving soundness of ProofOven's own symbolic semantics in `lean/`.
  2. **Unambiguous wire-format / parsing separation (`Comparse` lesson):** Explicitly track serialization/type-confusion assumptions in ProofOven's `.oven` → Tamarin/ProVerif translators (e.g., whether message formats are tagged/unambiguous vs. untyped).
  3. **Composable compromise labels (`can_flow`):** A clean conceptual model for expressing forward secrecy (FS) and post-compromise security (PCS) properties cleanly in ProofOven's protocol surface language before lowering to Tamarin/ProVerif.
