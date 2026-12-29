# Reference-Tool Study: CertiCrypt, SSProve, FCF & CryptHOL (Foundational Interactive Frameworks)

> **Scope:** Reference study for ProofOven Spec 17 Phase A2 (`specs/17-verified-reliability/orchestrator_prompt.md` §4 A2, §5.4, §7 O8).
> **Why grouped together:** All four are **foundational** game-hopping / compositional cryptographic proof frameworks embedded directly inside general-purpose proof assistants (**Coq/Rocq** or **Isabelle/HOL**), so their trusted base is the host proof assistant's kernel rather than a custom cryptographic logic implementation. We also note the modern **Rocq Interaction-Trees (ITrees) + RHL** framework used for Jasmin ML-KEM compiler security preservation (`research/arranzolmos2025_jasmin_mlkem.pdf`).

**Founding Papers:**
- **CertiCrypt:** Barthe, Grégoire & Zanella-Béguelin, *Formal Certification of Code-Based Cryptographic Proofs*, POPL 2009, DOI `10.1145/1480881.1480894`.
- **FCF:** Petcher & Morrisett, *The Foundational Cryptography Framework*, POST 2015, DOI `10.1007/978-3-662-46666-7_4`.
- **CryptHOL:** Lochbihler (ESOP 2016, DOI `10.1007/978-3-662-49498-1_20`); Basin, Lochbihler & Sefidgar, *CryptHOL: Game-Based Proofs in Higher-Order Logic*, Journal of Cryptology 33 (2020), DOI `10.1007/s00145-019-09341-z`.
- **SSProve:** Abate, Haselwarter, Rivas, Van Muylder, Winterhalter, Hrițcu, Maillard & Spitters, *SSProve: A Foundational Framework for Modular Cryptographic Proofs in Coq*, CSF 2021 (DOI `10.1109/CSF51468.2021.00048`) & TOPLAS 2023 (DOI `10.1145/3594735`); extended with Nominal SSP (Larsen & Schürmann, CSF 2025).

---

## 1. Semantics

All four frameworks formalize probabilistic games, adversaries, state, distributions, advantages, and composition inside a foundational logic, but make sharply different semantic design choices:

| Dimension | **CertiCrypt** (Coq) | **SSProve** (Coq/Rocq) | **FCF** (Coq/Rocq) | **CryptHOL** (Isabelle/HOL) |
|---|---|---|---|---|
| **Embedding** | Deep embedding (`pWhile` imperative language) | Deeply embedded stateful probabilistic code inside **SSP packages** (free monads + algebraic effects) | Shallow/embedded purely functional probabilistic language (`Comp A`) | Shallow embedding via coinductive **Generative Probabilistic Values (GPVs)** |
| **Adversaries** | `pWhile` programs with explicit PPT/losslessness judgments and memory-access constraints | Modular **packages** constrained by import/export oracle interfaces (`Interface`) | Higher-order Rocq functions taking oracle procedures inside `Comp` | Coinductive **Distinguishers** / GPVs issuing oracle queries and waiting for replies |
| **State isolation** | Global variable store; disjointness proved manually in pRHL via variable-set side conditions | **Structural State Separation (`fseparate`):** packages declare memory locations (`locs`); parallel composition `par` requires disjoint locations | Explicit functional state-passing combinators (no syntax-level separation logic) | **Constructive Cryptography (CC) resources** (probabilistic transition systems) composed via coinductive hiding/renaming interfaces |
| **Distributions** | **Alea** library: discrete sub-distributions (`distr A`) as expectation transformers (`(A → [0,1]) → [0,1]`) | Discrete sub-distributions integrated with `mathcomp-analysis` & probabilistic relational logic | Discrete finite/countable probability monad (`Comp A` interpreted into `Rat` / `Bvector` distributions) | Isabelle/HOL measure theory & discrete sub-probability monad (`spmf`) lifted into coinductive GPVs |
| **Advantages** | $|\Pr[G_0 : E] - \Pr[G_1 : E]|$ via Alea measures | Distance `Advantage` / `AdvOf` over package distinguishing games (`Adv(A, G0, G1)`) | Rational/real difference `|Pr[G0] - Pr[G1]|` on `Comp Bool` | Distinguisher distance between real and ideal resources (constructive security) |
| **Composition** | Monolithic game transformations (inline/transform code) | **Package algebra:** sequential linking (`link` / `∘`), parallel (`par` / `∥`), identity (`ID`), and interchange laws | Higher-order functional composition of schemes/oracles | **Universal / Constructive composition:** serial, parallel, converter wrapping, interface hiding/renaming |

*(Related Rocq baseline — `research/arranzolmos2025_jasmin_mlkem.pdf`: models games and Jasmin/x86-64 programs as coinductive **Interaction Trees (`itree E R`)** with step-indexed limit probabilistic semantics $\llbracket t \rrbracket = \lim_{n\to\infty} \llbracket t \rrbracket_n$, supporting almost-sure termination / rejection sampling and oracle systems $\langle \mathcal{A} \bowtie \mathcal{O} \rangle$.)*

---

## 2. Logic / Algorithm

- **CertiCrypt:** Pioneered machine-checked **pRHL** in Coq, with rules for bijective random sampling, dead-code elimination, loop invariants, eager/lazy swapping, and the **Fundamental Lemma (identical-until-bad)**, all proven sound directly against the `pWhile` Alea semantics.
- **SSProve:** Combines **two layers**:
  1. High-level **algebraic State-Separating Proof (SSP)** reasoning (triangle inequality, package linking/interchange, reduction packaging via `link`/`par`, disjoint-state hygiene).
  2. Low-level **Probabilistic Relational Hoare Logic** (built on Dijkstra monads / relational effect observations) to prove exact or up-to-bad equivalence of individual code packages.
- **FCF:** Uses a **relational program logic (`comp_spec`)** over its functional `Comp` monad with custom Coq tactics for game hops (swapping independent draws, one-time-pad bijections, identical-until-bad, hybrid induction) — no external SMT solvers.
- **CryptHOL:** Uses **coinductive bisimulation** and **relational parametricity** (`rel_spmf`, `rel_gpv`) over GPVs and `spmf` sub-probability distributions in Isabelle/HOL, proving identical-until-bad, lazy-sampling invariants, and constructive-cryptography composition theorems via Isabelle's `transfer`/`parametricity`/coinduction proof methods.
- *(Jasmin ML-KEM Rocq ITrees, `arranzolmos2025` §5):* Develops a **Relational Hoare Logic for Interaction Trees** based on *equivalence up-to-cutoff* ($\approx^u$) to handle undefined behavior (safety) alongside probabilistic bisimulation ($\approx$) and compiler-pass translation validation checkers.

---

## 3. Trusted Base & Soundness Argument

All four achieve the **strongest possible foundational soundness guarantee**: every security proof compiles down to a proof term (Coq/Rocq) or LCF theorem (Isabelle/HOL) checked by a small general-purpose kernel.

- **CertiCrypt, SSProve, FCF (Coq / Rocq):**
  - *Trusted base:* The **Coq/Rocq CIC kernel** (OCaml), independently cross-checkable via the standalone **`coqchk` / `rocqchk`** verifier on `.vo` files; plus any axioms reported by `Print Assumptions` (e.g., classical logic / functional extensionality / real analysis axioms from `mathcomp-analysis` in SSProve, or Alea axioms in CertiCrypt); plus the user's top-level security definition.
  - *Soundness argument:* Every pRHL rule, SSP interchange law, and identical-until-bad theorem is a **machine-checked theorem**, not an axiom.
- **CryptHOL (Isabelle/HOL):**
  - *Trusted base:* The **Isabelle/HOL LCF kernel** (Standard ML) and HOL axioms (infinity, choice, extensionality), verified during `isabelle build` with `quick_and_dirty` disabled and zero `sorry` / untrusted `oracle` tags (audited via `thm_deps`).
  - *Soundness argument:* All `spmf`, GPV, bisimulation, and constructive composition rules are definitional extensions proven inside HOL.

---

## 4. Expressibility & Limits

| Dimension | CertiCrypt | SSProve | FCF | CryptHOL |
|---|---|---|---|---|
| **Equational theories** | Full Coq algebra (manual) | Full Rocq + **MathComp** (groups, rings, finite fields) | Full Coq (bitvectors, groups, rational arithmetic) | Full Isabelle/HOL algebra + AFP libraries |
| **State & memory** | Global imperative store | Explicit typed memory locations + `fseparate` | Functional state passing | Coinductive stateful oracle resources (coalgebraic) |
| **Equivalence** | pRHL + identical-until-bad | Package algebra + relational logic + up-to-bad | `comp_spec` + identical-until-bad | Coinductive bisimulation (`rel_gpv`) + up-to-bad |
| **Probabilities** | Alea discrete sub-distributions; PPT cost logic | Discrete sub-distributions (`mathcomp-analysis`); concrete bounds | Rational discrete distributions (`Comp`); concrete bounds (finite/countable) | Full Isabelle `spmf` / measure theory; supports non-termination & rejection sampling |
| **Quantum / QROM** | Classical only | Classical (recent/ongoing work on post-quantum / SSP extensions; `UNVERIFIED` in mainline) | Classical only | Classical (Isabelle ecosystem separately has Unruh's **`qrhl-tool`** for QROM) |
| **Main practical limits** | **Unmaintained** (Coq 8.2–8.4); superseded by EasyCrypt; monolithic scripts | Steep learning curve (`mathcomp-analysis` + relational effects); heavy `Qed` times on large compositions | Targets older Coq (8.3–8.13); no SMT automation; some legacy dirs (`src/FCF/Broken`) unmaintained | Coalgebraic GPV equations can be verbose; heavy memory & build times in Isabelle |

---

## 5. Exact Verbatim Status Strings & Failure / Uncertainty Reporting

Because these frameworks are libraries inside **Coq/Rocq** or **Isabelle/HOL**, their status vocabulary is their host prover's vocabulary:

### Coq / Rocq (`coqc`, `coqchk` — CertiCrypt, SSProve, FCF)

| Condition | Exact Verbatim Output | Exit Code | ProofOven Mapping (if ever audited) |
|---|---|---|---|
| Theorem has zero axiom dependencies | `Closed under the global context` (from `Print Assumptions <thm>.`) | `0` | `PROVED` |
| Theorem depends on axioms / `Admitted` / `Parameter` | `Axioms:` followed by `<name> : <type>` lines (from `Print Assumptions <thm>.`) | `0` | `PROVED` iff all listed axioms are standard/catalogued; **`ADMITTED(listed)`** if any `Admitted` or uncatalogued `Axiom` appears |
| Proof closed with `Admitted.` | Compiles silently on `coqc` (no failure exit code!); lemma is registered as an axiom and exposed by `Print Assumptions` | `0` | **`ADMITTED(listed)`** — NEVER `PROVED` |
| Standalone kernel check (`coqchk`) | `Modules were successfully checked` | `0` | Confirms `.vo` kernel validity |
| Proof / type failure | `Error: ...` on `stderr` | non-zero (`1`) | `UNKNOWN(NO-PROOF)` / `MODEL-ILLFORMED` |

### Isabelle/HOL (`isabelle build` — CryptHOL)

| Condition | Exact Verbatim Output | Exit Code | ProofOven Mapping (if ever audited) |
|---|---|---|---|
| Clean session build (with `quick_and_dirty = false`) | `Finished <SessionName> (...)` / `FINISHED` | `0` | `PROVED` (iff `thm_deps` shows zero `Pure.skip_proof` / untrusted `oracle`) |
| Failed session build | `FAILED` / `*** FAILED` / `Failed sessions:` | non-zero | `UNKNOWN(NO-PROOF)` / `MODEL-ILLFORMED` |
| Unproven goal (`sorry` / `cheat` / `skip_proofs`) | Invokes oracle `Pure.skip_proof` / `Pure.skip_proofs`; under `quick_and_dirty`, warns that theorems used `Quick_and_Dirty` | `0` if `quick_and_dirty` enabled | **`ADMITTED(sorry / oracle)`** — NEVER `PROVED` |
| Function termination discovery | `Found termination order: ...` | `0` | Informational |

*(Note: Live captures are not required unless ProofOven adds a Coq/Isabelle adapter; currently ProofOven uses Lean 4 as its foundational kernel.)*

---

## 6. Known Soundness / Diagnostic Bugs & Required ProofOven Adapter Guards

- **Kernel soundness history:** Both Coq/Rocq and Isabelle/HOL have decades-long track records with very rare kernel bugs (e.g., historical Coq universe-polymorphism / guard-condition / module-subtyping issues, fixed upstream and cross-checked by `coqchk`). Neither CertiCrypt, SSProve, FCF, nor CryptHOL introduces a separate unverified proof kernel.
- **Framework-level pitfalls & diagnostic traps:**
  1. **Silent `Admitted` (Coq/Rocq) and `sorry`/`quick_and_dirty` (Isabelle):** Just like Lean's `sorry`, batch compilation can exit `0` with admitted lemmas unless `Print Assumptions` / `thm_deps` (and disabling `quick_and_dirty`) are enforced.
  2. **Legacy / broken sub-files (FCF):** `adampetcher/fcf` contains unmaintained or `Admit`-bearing files under `src/FCF/Broken` and legacy case studies.
  3. **Complexity & PPT gap:** Like Lean's HOPSCOTCH, SSProve, FCF, and CryptHOL generally prove **concrete reduction inequalities** without mechanizing polynomial-time Turing-machine complexity of reductions (CertiCrypt was an exception with an explicit PPT logic, at high annotation cost).
  4. **Axiom creep via math libraries:** Heavy dependency chains (e.g., `mathcomp-analysis` in SSProve) introduce classical/real-analysis axioms that must be audited via `Print Assumptions` to ensure no inconsistency or hidden cryptographic assumption slipped in.
- **Adapter guards (if ProofOven ever exports to SSProve/Rocq):** Require `coqchk` + `Print Assumptions` whitelist check (only standard Rocq/MathComp axioms + catalogued crypto assumptions; zero `Admitted`).

---

## 7. Standard Benchmarks, Upstream Suites & Licenses

| Tool | Host Prover & License | Framework License | Repository | Standard Benchmarks / Examples |
|---|---|---|---|---|
| **CertiCrypt** | Coq (**LGPL-2.1+**) | **Custom / Unspecified academic** (no OSI LICENSE file in repo) | `github.com/EasyCrypt/certicrypt` | OAEP (improved bound), FDH signatures (Coron's optimal bound), ElGamal, Hashed ElGamal. |
| **SSProve** | Coq / Rocq (**LGPL-2.1+**) | **MIT** (`coq-ssprove.opam`) | `github.com/SSProve/ssprove` | ElGamal IND-CPA (from LDDH), PRF-based encryption, KEM-DEM composition, Sigma-protocols / Schnorr, commitments, Nominal SSP examples. |
| **FCF** | Coq (**LGPL-2.1+**) | **Apache-2.0** (`LICENSE`, `coq-fcf.opam`) | `github.com/adampetcher/fcf` | HMAC security proof, Searchable Symmetric Encryption (SSE), PRF/block-cipher constructions, ElGamal, DRBG. |
| **CryptHOL** | Isabelle/HOL (**BSD 3-Clause**) | **BSD 3-Clause** (AFP) | `isa-afp.org/entries/CryptHOL.html` | Constructive cryptography (OTP, secure channels, commitments), Sigma-protocols, Merkle trees, ElGamal, PRF/PRP, universal composition. |

**Licensing note:** SSProve (**MIT**), FCF (**Apache-2.0**), and CryptHOL (**BSD 3-Clause**) are permissively licensed; CertiCrypt has **no standard OSI license** and must NOT have code copied. Note also that Coq/Rocq itself is **LGPL-2.1+**, so any optional Rocq integration must invoke `coqc`/`rocqchk` as an external process only.

---

## 8. Exact Recommendation for ProofOven

- **Role:** **Architectural reference models — do NOT translate to or depend on Coq/Rocq or Isabelle/HOL as default engines** (ProofOven already commits to **Lean 4** as its single foundational kernel per §2 principle 12 and §5.4). Optionally, SSProve's published benchmarks (ElGamal, PRF-encryption, KEM-DEM, Sigma/Schnorr) and FCF's HMAC benchmark serve as **O10 literature ground-truth corpus cases** in Phase C.
- **Concrete design lessons to ADOPT into ProofOven's `CoreV3` / Lean kernel (`lean/ProofOven/Kernel/`):**
  1. **From SSProve (State-Separating Proofs):**
     - Adopt **explicit location sets (`locs`) and structural state-disjointness (`fseparate`)** as first-class checks in `StatePkg.lean` and `CoreV3.lean`, along with **algebraic package linking/interchange laws** (`link`, `par`, `ID`). This separates *structural modularity* (checking that a reduction doesn't touch challenger secrets and wires interfaces cleanly) from *local relational hops*.
  2. **From FCF:**
     - ProofOven's `CoreV3.lean` already mirrors FCF's key insight: **exact finite rational/natural-number probability semantics** avoids pulling in heavy real measure theory (`Mathlib` / `mathcomp-analysis`) while keeping elaboration fast and axiom sets minimal (`[propext, Quot.sound]`). Extend this carefully with clean finite-support sampling combinators and verified identical-until-bad rules.
  3. **From CryptHOL & Rocq ITrees (`research/arranzolmos2025_jasmin_mlkem.pdf`):**
     - When ProofOven eventually supports **unbounded loops / rejection sampling** (e.g., lattice KEMs like ML-KEM) or **reactive multi-round / UC functionalities**, step-indexed limits of coinductive **Interaction Trees (`itree`)** or **GPVs** with bisimulation up-to-cutoff ($\approx^u$) provide a clean unified semantics — avoiding infinite-tape measure-theoretic plumbing.
  4. **From CertiCrypt:**
     - CertiCrypt proved that mechanizing pRHL *inside* a proof assistant is sound, while its successor EasyCrypt showed that raw manual pRHL is too heavy for working cryptographers unless backed by structured automation. ProofOven's hybrid architecture — **untrusted Rust proposers + small Lean `CoreV3` certificate checker** — captures CertiCrypt's foundational TCB without forcing users to hand-write Coq pRHL scripts.
