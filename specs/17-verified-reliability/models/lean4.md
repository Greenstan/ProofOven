# Reference-Tool Study: Lean 4 (Kernel, Axiom Hygiene & Cryptographic Probability Libraries)

> **Scope:** Reference study for ProofOven Spec 17 Phase A2 (`specs/17-verified-reliability/orchestrator_prompt.md` §4 A2, §5.4, §7 O8).
> **Repository context:** ProofOven pins `leanprover/lean4:v4.16.0` in `lean/lean-toolchain` with **no Mathlib dependency** (`lean/lakefile.toml`). Its trusted certifying kernel lives in `lean/ProofOven/Kernel/` (notably `CoreV3.lean`, `PRHL.lean`, `HopProofV2.lean`, `TreeForking.lean`, `HCoeff.lean`, `Indiff.lean`, `Agm.lean`), with metatheory in `lean/ProofOven/Metatheory/` (`AxiomAudit.lean`, `GameIrSoundness.lean`, `RewriteSoundness.lean`) and isolated Tier-B libraries (`Measure.lean`, `Quantum.lean`, `DensitySem.lean`).

---

## 1. Semantics

Lean 4 is a general-purpose interactive theorem prover and functional programming language founded on **Dependent Type Theory** — specifically a variant of the **Calculus of Inductive Constructions (CIC)** with:
- A hierarchy of predicative universes `Type u` (`Sort (u + 1)`) and an impredicative, proof-irrelevant proposition universe `Prop` (`Sort 0`).
- Inductive types, structures (single-constructor inductives with primitive `.proj` projections), quotient types (`Quot`), and universe polymorphism.
- Definitional equality (`is_def_eq`) combining $\beta\delta\iota\zeta$-reduction, $\eta$-equivalence for functions and structures, and proof irrelevance for `Prop`.

Because Lean 4 is a general foundational logic rather than a domain-specific cryptographic DSL, a **program, adversary, game, or protocol** is whatever mathematical object a library defines via either a **shallow embedding** or a **deep embedding**:

- **Shallow embedding (VCVio / HOPSCOTCH / Mathlib `PMF`):**
  - *Schemes & distributions:* Ordinary Lean functions returning `PMF α` (from Mathlib `Mathlib.Probability.ProbabilityMassFunction`, built on `ENNReal` and `MeasureTheory`).
  - *Oracles & games (HOPSCOTCH, `research/dziembowski2026_hopscotch_game_hopping_lean4.pdf` §2.2):* An oracle interface is a VCVio `OracleSpec I := I → Type`. A stateful randomized oracle `OracleImpl O` packs a `stateType`, an `initialState : PMF stateType`, and `queries : QueryImpl O (StateT stateType PMF)`.
  - *Adversaries & oracle reductions (VCVio / HOPSCOTCH):* Represented via free monads `OracleComp S α` over an extended query signature (`withPMFSpec O` / `withPMFAndStateSpec S O`). Composition `R ⋄ O` interprets reduction queries via `simulateQ` into `StateT (σ × τ) PMF`.
  - *Indistinguishability proofs (HOPSCOTCH):* Explicit `Type`-valued (proof-relevant) inductive objects `IndistinguishableI A b o1 o2` recording `obsEqB`, `reduction`, `assumption`, `symm`, `trans`, and parameterized `longSequence` hybrids. Because they live in `Type` rather than `Prop`, the computational soundness theorem can inspect the proof tree to count assumption occurrences $n_a$ and construct concrete reductions $R_a$.
- **Deep embedding (ProofOven `lean/ProofOven/Kernel/CoreV3.lean`):**
  - Programs/games are first-order ASTs (`CoreProg` / `GameIr`), adversaries are explicitly isolated stateful randomized abstractions (`CoreAdversary`), and denotational semantics is given by exact finite sums over `Nat` (`sumR`, `bsum`) with `NonNegRat` rational bounds — requiring zero Mathlib and zero `Real`/`MeasureTheory` imports.

---

## 2. Logic / Algorithm

Lean 4 separates **untrusted proof production** from **trusted proof checking**:
- **Elaborator & tactic engine (untrusted):** Metaprogramming in Lean (`TacticM`, `MetaM`, `simp`, `simprocs`, `omega`, `grind`, custom tactics such as HOPSCOTCH's `game_hopping`, `by_abstraction`, `by_rand_abstraction`, `sPMF`) synthesizes a raw kernel term `Expr`.
- **Kernel type checker (trusted):** Written in C++ (`src/kernel/`), checks that every declaration's type is well-sorted and its proof term inhabits that type under definitional equality (`is_def_eq`), strict positivity for inductives, and termination/well-foundedness via structural recursion (encoded via recursors).
- **Cryptographic proof algorithms in Lean 4 libraries:**
  - *HOPSCOTCH (`research/dziembowski2026_hopscotch_game_hopping_lean4.pdf` §2.3–2.4):* Proves observational equivalence (`ObsEq`, equality of output distributions over all finite query lists) via **deterministic and randomized state abstraction** (`correctAbstraction`, `correctAbstractionBind`) rather than a relational Hoare logic. Proves completeness of randomized state abstraction (`behavioralRestricted_complete`) and a concrete computational soundness theorem (`computationalSoundness`) deriving $|\text{adv}_d(o_1, o_2)| \le \sum_{a \in A \cup \bar{A}} n_a \cdot |\text{adv}_{d \diamond R_a}(a.1, a.2)|$.
  - *VCVio (Tuma & Hopper 2024; Tuma et al. 2026, ePrint 2026/899):* Models oracle effects and handlers via free monads (`OracleComp`, `OracleSpec`, `simulateQ`), supporting probabilistic reasoning, query counting, rewinding/forking lemmas, and Fiat–Shamir transforms.
  - *ProofOven `CoreV3` / `GameIr`:* Certificate-checking approach — Rust proposers emit concrete proof certificates; a pure Lean checker function (`checkReductionCertV3`, `checkHopChainV2`) returns `Bool`, and metatheory theorems (`checkReductionCertV3_sound`, `checkHopChainV2_sound`) prove that `checker cert = true` implies the semantic security inequality.

---

## 3. Trusted Base & Soundness Argument

- **De Bruijn criterion:** Every proof term produced by tactics, automation, or external certificate translators is re-checked by Lean's small C++ kernel (~10k LOC in `src/kernel/`).
- **Standard foundational axioms in Lean 4:**
  1. `propext` (propositional extensionality)
  2. `Quot.sound` (quotient soundness)
  3. `Classical.choice` (axiom of choice; note that `CoreV3.lean` aims for `[propext, Quot.sound]` only, while `AxiomAudit.lean` allows `[propext, Classical.choice, Quot.sound]`)
- **Meta-theoretic justification:** Mario Carneiro's M.S. thesis (*The Type Theory of Lean*, CMU 2019) proves relative consistency of Lean's type theory (including `Prop`, `Quot`, `propext`, `Classical.choice`, and inductive types) with respect to ZFC + inaccessible cardinals.
- **Independent external kernel verification:** Tools such as `lean4checker` (and independent alternative kernels like `nanoda`) re-check exported `.olean` / environment declarations without running the Lean elaborator or tactic engine.
- **Additional TCB for `native_decide`:** Using `native_decide` expands the TCB to the **entire Lean 4 compiler, runtime, C++ toolchain, and any `@[implemented_by]` / `@[extern]` FFI overrides**, tracked via `Lean.ofReduceBool` (and `Lean.trustCompiler` in Lean 4 versions that emit it). **ProofOven MUST ban `native_decide` and all compiler-trust axioms on security paths.**
- **Additional TCB for ProofOven's Lean bridge:** Beyond the Lean kernel itself, ProofOven's TCB includes (a) the statement definitions in `lean/ProofOven/Kernel/` (does the Lean theorem statement faithfully capture the cryptographic notion?), and (b) the bridge (`compiler/crates/proofoven-lean-bridge`) that lowers the user's `.oven` program into the Lean statement checked by the kernel (spec §7 O8: elaborated statements must match the user's program, not merely names).

---

## 4. Expressibility & Limits

| Dimension | Capability in Lean 4 | Key Limitations |
|---|---|---|
| **Equational theories** | Arbitrary algebraic structures (groups, rings, fields, pairings, bitvectors, polynomials, lattices) expressible directly in CIC. | Without Mathlib, ProofOven must maintain self-contained lawful interfaces (e.g., `CycGroup` in `CoreV3.lean`). |
| **State & control flow** | Purely functional via state monads (`StateT`), free monads (`OracleComp`), or deep-embedded imperative ASTs (`GameIr`). | Unbounded loops / rejection sampling require coinduction, ITrees, fuel/step-indexed limits, or `MeasureTheory` limits (not primitive in `CoreV3`). |
| **Equivalence properties** | Exact observational equivalence (`ObsEq`), relational couplings (`PRHL`), and exact/bounded total variation distance. | Relational program logic tactics (like EasyCrypt's `pRHL` + SMT) are not built-in; automation must be written per framework. |
| **Probabilities** | Finite discrete sums (`CoreV3`, no Mathlib), discrete `PMF` (`Mathlib`/`VCVio`/`HOPSCOTCH`), or continuous `MeasureTheory` (`Mathlib`). | Asymptotic PPT complexity is **not** natively formalized in Lean (HOPSCOTCH §2.4 leaves polynomial-time complexity of reductions as an external side condition; CSLib arXiv:2602.04846 is early ongoing work). |
| **Quantum / QROM** | Expressible in principle (e.g., `lean/ProofOven/Quantum.lean` and `DensitySem.lean` as isolated Tier-B libraries, or Mathlib Hilbert-space formalizations). | No battle-tested Lean 4 QROM library comparable to EasyPQC or Isabelle's `qrhl-tool` exists yet; HOPSCOTCH §4 notes bad-event / error-bounded transitions and PPT are future work. |

---

## 5. Exact Verbatim Status Strings & Failure / Uncertainty Reporting

> **Version reference:** `leanprover/lean4:v4.16.0` (released February 3, 2025; pinned in `lean/lean-toolchain`).
> **Verification caveat:** Because `lean`/`lake` is not invoked during read-only Phase A2, all strings below are verified from Lean 4.16.0 documentation/sources; **Phase C MUST capture live `lean` / `lake` output on the pinned v4.16.0 binary** to unit-test ProofOven's status parser (§1.1).

| Condition | Exact Verbatim Lean 4 Output / Signal | Exit Code | ProofOven Mapping (§1.1) |
|---|---|---|---|
| Clean check, zero axioms | `'<decl>' does not depend on any axioms` (from `#print axioms <decl>`) | `0` | `PROVED` (if statement matches user program) |
| Clean check, standard classical axioms only | `'<decl>' depends on axioms: [propext, Classical.choice, Quot.sound]` (subset/order varies) | `0` | `PROVED` (kernel-checked) |
| Unproven obligation (`sorry`) | Warning: `declaration uses 'sorry'` (or ``declaration uses `sorry` `` with `warning: <file>:<line>:<col>: ...`); `#print axioms` reports `sorryAx` | `0` (unless `-DwarningAsError=true`) | **`ADMITTED(sorryAx)`** — NEVER `PROVED` |
| `#eval` on `sorry`-dependent term | `Aborting evaluation since the expression depends on the 'sorry' axiom, which can lead to runtime instability and crashes. To attempt to evaluate anyway despite the risks, use the '#eval!' command.` | non-zero / error | `ADMITTED` / error |
| Native evaluation (`native_decide`) | `#print axioms` reports `Lean.ofReduceBool` (and/or `Lean.ofReduceNat`, `Lean.trustCompiler`) | `0` | **`ADMITTED(native_decide / compiler trust)` or REJECT** — NEVER `PROVED` |
| Custom / catalogued assumption axiom | `#print axioms` reports `<CustomAxiomName>` | `0` | `PROVED` **only if** `<CustomAxiomName>` is in the explicitly catalogued assumption set `A` for the obligation; otherwise **`ADMITTED(unlisted axiom)`** |
| Kernel / elaboration / tactic failure | `error: <file>:<line>:<col>: <message>` (e.g., `type mismatch`, `unsolved goals`, `tactic 'decide' failed`) | non-zero (`1`) | `UNKNOWN(NO-PROOF)` or `MODEL-ILLFORMED` |
| Timeout / heartbeat exhaustion | `error: ... (deterministic) timeout at ...` (`maxHeartbeats`) | non-zero (`1`) | `UNKNOWN(INCONCLUSIVE(timeout))` |

**Critical pitfall:** By default, `lean` and `lake build` exit with **exit code `0`** even when files contain `sorry`, custom `axiom` declarations, or `native_decide`! Exit code `0` alone NEVER proves soundness.

---

## 6. Known Soundness / Diagnostic Bugs & Required ProofOven Adapter Guards

### Known Lean 4 Soundness Bugs (Verified against `leanprover/lean4`)

1. **Nested Inductive Types & Phantom Parameters / `.proj` Bug (Issue `#14576`, fixed by PR `#14577`, July 2026):**
   - *Affected versions:* **All Lean 4 versions up to and including `v4.31.0`** — **this INCLUDES ProofOven's pinned `v4.16.0`!**
   - *Mechanism:* `src/kernel/inductive.cpp` failed to validate that `.proj` expressions in nested inductive declarations matched the intended structure when phantom parameters vanished from auxiliary types; combined with expression hash collisions, a crafted metaprogram calling `addDecl` could produce an axiom-free kernel-accepted proof of `False`.
   - *Impact on ProofOven:* Only exploitable via crafted nested inductive declarations / untrusted metaprogramming, not standard generated certificates — **but** ProofOven must still guard against it and plan a toolchain upgrade once a patched Lean 4 release is vetted.
2. **`native_decide` / `reduceBool` Side-Effect Leakage (Issue `#2654`, October 2023):**
   - *Mechanism:* Before the fix, `Lean.reduceBool` / `Lean.reduceNat` were `opaque` rather than tracked axioms, allowing `IO` / `RealWorld` smuggling via `native_decide` to prove `False` with an empty `#print axioms` list. Even post-fix, `native_decide` trusts the entire compiler, `@[implemented_by]`, and FFI overrides (`Lean.ofReduceBool` / `Lean.trustCompiler`).
3. **Order-Dependent `is_def_eq` Caching Bug (Issue `#14806`, addressed in `v4.34.0`):**
   - *Mechanism:* Union-find caching of incomplete `is_def_eq` checks made definitional equality depend on historical query order.
4. **External Checker Discrepancies (`lean4checker`, e.g., Issue `#16730`):**
   - *Mechanism:* Discrepancies in how external checkers validated `Expr.proj` nodes or export files compared to the C++ kernel.
5. **Silent `sorry` & `@[implemented_by]` / `unsafe` / `partial` Misuse:**
   - `partial` definitions rely on `Inhabited` / opaque compiler recursion (cannot reduce in kernel, though kernel stays sound if treated as opaque constant via `Classical.choice`/`Nonempty`); `@[implemented_by]` replaces runtime code while keeping the logical definition — dangerous if combined with `native_decide` or `#eval`-based checking.

### Required ProofOven Adapter Guards (O8)

1. **Mandatory `#print axioms` / `CollectAxioms` Gate on EVERY Checked Theorem:**
   - Mirror and expand `lean/ProofOven/Metatheory/AxiomAudit.lean`: allow **only** `[propext, Classical.choice, Quot.sound]` (and preferably `[propext, Quot.sound]` inside `ProofOven.Kernel`), plus explicitly enumerated, digest-bound assumption axioms for the specific theorem.
   - Explicitly **reject** `sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`, and any unlisted axiom.
2. **Ban `native_decide`, `unsafe`, `@[implemented_by]`, and user-supplied metaprograms in generated certificate files:**
   - Certificate files emitted by `proofoven-lean-bridge` must contain only pure kernel terms/checker invocations (`decide` / `rfl` / kernel proof terms), never `native_decide` or custom `elab`/`macro` blocks.
   - Compile with `-DwarningAsError=true` so `declaration uses 'sorry'` is a hard build failure.
3. **Elaborated Statement Binding (Anti-Vacuity / Anti-Spoofing):**
   - Never trust theorem names alone (§7 O8). Verify that the elaborated type of the kernel-checked theorem is structurally identical to the statement generated from the user's `.oven` program and claim digest.
4. **Independent Checker & Toolchain Upgrade Path:**
   - Because `v4.16.0` precedes the `#14576` (`v4.32+`) and `#14806` (`v4.34+`) kernel fixes, (a) forbid nested inductive declarations in generated Lean files, (b) add `lean4checker` as a CI cross-check on compiled `.olean` files, and (c) track upgrading `lean/lean-toolchain` to a post-`#14576`/`#14806` Lean 4 release in `plan/risks.md`.

---

## 7. Standard Benchmarks, Upstream Suites & Licenses

| Project | License | Notable Cryptographic Benchmarks / Suites |
|---|---|---|
| **Lean 4** (`leanprover/lean4`) | **Apache-2.0** | Core language & kernel test suite (`tests/lean/run/`, kernel regression tests). |
| **Mathlib4** (`leanprover-community/mathlib4`) | **Apache-2.0** | `Mathlib.Probability.ProbabilityMassFunction` (`PMF`), `Mathlib.MeasureTheory`, finite group theory. (Not used by ProofOven's `lean/` workspace.) |
| **VCVio** (Tuma et al., ePrint 2024 & 2026/899) | **Apache-2.0** | Oracle computations (`OracleComp`, `OracleSpec`), ElGamal, Forking Lemma, Fiat–Shamir transform, stateful oracle indistinguishability. |
| **HOPSCOTCH** (`github.com/ravst/Hopscotch`, Dziembowski et al., arXiv:2608.06261) | **MIT** | IND-RAND $\Rightarrow$ IND-CPA, Encrypt-then-MAC (IND-CCA), ElGamal one-time uniform ciphertexts from DDH, OTS $\Rightarrow$ public-key IND-CPA (query-bounded hybrid), **GGM PRF at arbitrary non-constant depth $\kappa$** (lazy cache + paired-cache randomized abstractions). |

All four licenses (**Apache-2.0** and **MIT**) are permissive and compatible with ProofOven's MIT license; per Spec 17 rules, we study their models and benchmark specifications without copying upstream code.

---

## 8. Exact Recommendation for ProofOven

- **Role (`KERNEL` trust level, §5.4):** Lean 4 IS ProofOven's primary foundational **trusted kernel** for computational proofs (`CoreV3` / `HopProofV2` / `GameIrSoundness`).
- **What ProofOven's no-Mathlib Lean 4.16.0 kernel should ADOPT (design patterns, not code copying):**
  1. **From HOPSCOTCH (`research/dziembowski2026_hopscotch_game_hopping_lean4.pdf`):**
     - **Proof-relevant (`Type`-valued) game-hopping proof objects** so the soundness theorem inspects the hop tree to compute exact assumption multiplicities $n_a$ and explicit composite reductions $R_a$, including parameter-dependent `longSequence` hybrids and explicit query bounds `b : N∞`.
     - **Deterministic & randomized state abstraction** (and bounded state abstraction with a valuation $v : S_1 \to \mathbb{N}$) as a lightweight, logic-free equivalence rule for `CoreV3` — cleanly handling state reshuffling, redundant-state invariants, forgetting irrelevant state, and eager-to-lazy random-oracle sampling without needing full pRHL tactics.
  2. **From VCVio:**
     - Clean separation of **oracle specifications** (`I → Type`) from **stateful probabilistic oracle implementations** and **free-monad reductions**, giving compositional query accounting.
  3. **For ProofOven's no-Mathlib constraint:**
     - Keep `ProofOven.Kernel` strictly **no-Mathlib** (sub-second elaboration, exact `Nat` finite sums + `NonNegRat` bounds, `[propext, Quot.sound]` only) for fast push-button certificate checking.
     - Close current gaps in `CoreV3`: add **query-bounded & parameter-dependent hybrid chains**, **exact bad-event / identical-until-bad reasoning** (which HOPSCOTCH §4 also identifies as needed), **complete `AxiomAudit.lean` coverage** of `CoreV3` / `CoreV3Mac` / `CoreV3Sim` / `CoreV3Hybrid` / `CoreV3Correct` (notice `AxiomAudit.lean` currently audits `HopProofV2`/`GameIrSoundness` and `RewriteSoundness`, NOT yet `CoreV3*`!), and **elaborated statement verification** in `proofoven-lean-bridge`.
  4. **Toolchain & cross-check:** Keep Lean 4 invoked as an external process via `lake`/`lean`; add `lean4checker` in CI and plan an upgrade off `v4.16.0` to close `#14576` and `#14806`.
