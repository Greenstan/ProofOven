# Reference-Tool Study: EasyCrypt

> **Scope:** Reference study for ProofOven Spec 17 Phase A2 (`specs/17-verified-reliability/orchestrator_prompt.md` §4 A2, §5.4, §7 O4/O12).
> **Primary local sources:** `research/almeida2019_jasmin_last_mile.pdf`, `research/arranzolmos2025_jasmin_mlkem.pdf`.
> **Founding papers:** Barthe, Grégoire, Heraud & Zanella-Béguelin (CRYPTO 2011, DOI `10.1007/978-3-642-22792-9_5`); Barthe, Dupressoir, Grégoire, Kunz, Schmidt & Strub (FOSAD 2014, DOI `10.1007/978-3-319-10082-1_6`).

---

## 1. Semantics

EasyCrypt is an interactive proof assistant purpose-built for **code-based game-playing proofs** in the computational model (and, via Jasmin extraction, for functional correctness and constant-time verification of cryptographic implementations).

- **Programs (`pWhile`):** Imperative probabilistic procedures (`proc`) inside **modules** (`module`), with:
  - local and module-scoped global variables (no native pointers; memory is modeled as a global variable, e.g., `Glob.mem : global_mem_t` in the Jasmin embedding, `research/almeida2019_jasmin_last_mile.pdf` §4.3);
  - deterministic assignments (`x <- e`), probabilistic sampling (`x <$ d` from a discrete sub-distribution `d : 'a distr`), conditionals (`if`), `while` loops, and procedure calls (`x <@ M.p(args)`).
  - Denotational semantics maps a procedure and an initial memory $m$ to a **discrete sub-distribution** over final memories (losslessness = total probability mass $1$; diverging traces carry mass $0$).
- **Module system & adversaries:**
  - **Module types (`module type`)** specify procedure signatures (interfaces), analogous to OCaml signatures.
  - **Adversaries** are **abstract modules** universally quantified over a module type, with explicit **memory-access restrictions** (e.g., `module A : Adv { -G }` forbids `A` from reading/writing `G`'s global state) and optional oracle parameters (functors `module G(A : Adv)`).
  - **Theories & cloning (`theory`, `clone`):** Parametric mathematical theories (types, operators, distributions, axioms, lemmas) instantiated via `clone` with type/operator/axiom realizations.
- **Games & advantages:** A security game is a module procedure returning a Boolean (or value); probabilities are first-class real terms `Pr[G.main(x) @ &m : event]` in the ambient higher-order logic, and advantages are real-valued expressions (e.g., `|Pr[G0.main() @ &m : res] - Pr[G1.main() @ &m : res]|`).

---

## 2. Logic / Algorithm

EasyCrypt embeds **four hard-coded program logics** inside an ambient **classical higher-order logic (HOL)** (without dependent types — see `research/almeida2019_jasmin_last_mile.pdf` §4.2):

1. **HL (Hoare Logic):** `hoare [ M.p : P ==> Q ]` — partial correctness for deterministic/possibilistic properties (every terminating execution from $P$ satisfies $Q$).
2. **pHL (Probabilistic Hoare Logic):** `phoare [ M.p : P ==> Q ] (= | <= | >=) e` — bounds the exact probability $\Pr[M.p \text{ @ } m : Q]$ from initial memories satisfying $P$. Used for losslessness (`phoare [ M.p : true ==> true ] = 1%r`) and concrete failure/success probability bounds.
3. **pRHL (Probabilistic Relational Hoare Logic):** `equiv [ M1.p1 ~ M2.p2 : P ==> Q ]` — relates two procedures over left memory `{1}` and right memory `{2}` via probabilistic couplings (`rnd` with bijection $f$, `wp`, `sp`, `sim`, `swap`, `inline`, `call`, `while` including asynchronous/lockstep loops, `eager` for lazy/eager sampling). Supports the **Fundamental Lemma of Game-Playing** (identical-until-bad via `byequiv` + `upto` / `fel` failure-event lemma).
4. **eHL (Expectation / Expected Hoare Logic, `ehoare`):** `ehoare [ M.p : Phi ==> Psi ]` — relates pre- and post-expectations mapping states to extended non-negative reals $\mathbb{R}_{\ge 0}^\infty$, used for expected cost/complexity bounds, query/time accounting, and quantitative reasoning (integrating with pRHL via hopping rules).

**SMT discharge pipeline:**
- Interactive tactics (`proc`, `wp`, `rnd`, `sim`, `auto`, `fel`, `eager`, `ring`, `algebra`) reduce program-logic goals to pure ambient HOL verification conditions (VCs).
- VCs are discharged automatically via `smt(...)` through **Why3** (`easycrypt why3config`, `easycrypt.project` prover pins), which translates goals to external SMT solvers: **Z3**, **cvc5**, and **Alt-Ergo** (plus optional Vampire/E).
- Proof by computation (canonical rewriting) was also added for low-level Jasmin/SIMD functional proofs (`research/almeida2019_jasmin_last_mile.pdf` §4.1).

---

## 3. Trusted Base & Soundness Argument

- **Hard-coded TCB (not foundational like Coq/Lean):** As explicitly noted in `research/almeida2019_jasmin_last_mile.pdf` §4.1: *"the language and program logics are hard-coded in EasyCrypt — and thus belong to the Trusted Computing Base."* EasyCrypt does **not** emit checkable proof terms to a small external kernel.
- **Components in the EasyCrypt TCB:**
  1. EasyCrypt's OCaml implementation of its parser, type-checker, module/functor/clone checker, memory-restriction checker, and all four program logics (HL, pHL, pRHL, eHL) + tactics (`fel`, `eager`, `sim`, `byequiv`, etc.).
  2. EasyCrypt's standard library theories and axioms.
  3. The **EasyCrypt-to-Why3** VC translator (`ecSmt.ml`) + **Why3** itself + the invoked **SMT solvers** (Z3, cvc5, Alt-Ergo) — SMT answers (`unsat`) are trusted without proof reconstruction.
  4. When combined with **Jasmin** (`research/almeida2019_jasmin_last_mile.pdf` §4.3; `research/arranzolmos2025_jasmin_mlkem.pdf` §1, §4.4): the Jasmin-to-EasyCrypt extraction, the axiomatic Jasmin memory/instruction model in EasyCrypt, the Apron-based Jasmin safety analyzer (since the EasyCrypt embedding is only sound for safe Jasmin programs), and — when chaining to assembly-level ML-KEM — the Rocq-verified Jasmin compiler + x86-64 model + the unmechanized glue assumption that the EasyCrypt `KEM-IND-CCA` theorem matches the Rocq ITree `KEM-IND-CCA` definition (`research/arranzolmos2025_jasmin_mlkem.pdf` §4.4).
- **Soundness argument:** Pen-and-paper soundness proofs for pRHL/HL/pHL (inherited conceptually from CertiCrypt's Coq-mechanized semantics) and eHL, rather than a single machine-checked kernel over EasyCrypt's actual OCaml codebase.

---

## 4. Expressibility & Limits

| Dimension | Capability in EasyCrypt | Key Limitations |
|---|---|---|
| **Equational theories** | Full HOL theories with cloning (`Ring`, `Field`, `Group`, `ZModP`, bitstrings, polynomials, lattices/modules for ML-KEM/Kyber). | No dependent types (`research/almeida2019_jasmin_last_mile.pdf` §4.2); fixed-size arrays/words often require code generation or theory cloning per width. |
| **State & memory** | Rich imperative global/local state, module-scoped memory isolation (`{ -M }`), adversarial procedures with oracle access. | No native pointers or heap (emulated via global maps); memory aliasing bugs have historically been a delicate area (PR #789). |
| **Equivalence properties** | First-class pRHL (`equiv`), relational loop rules (including unequal iteration counts for SIMD vectorization), constant-time leakage non-interference via `sim` (`almeida2019` §4.4). | Interactive — requires expert proof scripts; **never push-button automatic** for non-trivial reductions (§5.4). |
| **Probabilities** | Discrete sub-distributions (`distr`), exact/bounded `Pr[...]`, `phoare`, `fel`, `ehoare` expectations, almost-sure termination (e.g., ML-KEM rejection sampling). | Continuous distributions are not native; lazy-vs-eager sampling in pRHL is famously subtle (Metere & Dong 2023; `dziembowski2026` §1.2). |
| **Quantum / QROM** | Vanilla EasyCrypt targets **classical** PPT adversaries. **EasyPQC** (Barbosa et al., `pqRHL`) extends EasyCrypt with quantum variables, unitaries, measurements, and QROM/O2H reasoning (FDH, GPV08, FO transform). | EasyPQC / `pqRHL` is a specialized extension rather than default mainline EasyCrypt; standard ML-KEM EasyCrypt proofs use classical ROM / Hashed MLWE (`arranzolmos2025` §4.4) or external QROM reductions. |

---

## 5. Exact Verbatim Status Strings & Failure / Uncertainty Reporting

> **Version reference:** EasyCrypt uses date-based rolling release tags (e.g., `r2026.05` on `github.com/EasyCrypt/easycrypt`, `main` branch).
> **Verification caveat:** Because `easycrypt` is not installed/invoked during read-only Phase A2, exact CLI stdout/stderr formatting for the pinned release tag MUST be captured live in Phase C (§1.1); any line not directly verified from upstream logs is marked `UNVERIFIED`.

| Condition | CLI Command / Output Pattern | Exit Code | ProofOven Mapping (§1.1) |
|---|---|---|---|
| File checks cleanly, **zero** `admit`/`admitted`/`axiom` | `easycrypt <file>.ec` (or `easycrypt compile <file>.ec`) finishes with no `[error-...]` / `[critical]` diagnostics (typically silent on stdout) | `0` | `PROVED` (only **after** ProofOven's source audit confirms zero `admit`/`admitted` and only catalogued `axiom`s) |
| File uses `admit.` or `admitted.` or uncatalogued `axiom` | **EasyCrypt prints NO error and NO default warning**, and exits **`0`**! | `0` | **`ADMITTED(listed)`** — ProofOven MUST parse/scan the `.ec` file (and all transitive `require`d local theories) for `admit`, `admitted`, and `axiom` |
| Proof goal / SMT discharge failure | `cannot prove goal (strict)` / `[error-...]` on `stderr` with file/line/col; SMT backends may report `unknown` or `timeout` | non-zero (`1`) | `UNKNOWN(NO-PROOF)` (or `INCONCLUSIVE(timeout)` on SMT timeout) |
| Internal EasyCrypt assertion / crash | `[critical] anomaly: File "src/...", line ..., characters ...: Assertion failed.` on `stderr` | non-zero | `UNKNOWN(INCONCLUSIVE)` + file adapter bug |
| Test runner unknown target | `runtest: error: unknown scenario: ...` | non-zero | Tool invocation error (`UNKNOWN`) |

**Key diagnostic limitations:**
- EasyCrypt has **no `-no-admit` CLI flag** and **no global `#print axioms` dependency walker** comparable to Lean or Coq (`print axiom <name>.` inspects a single named declaration only).
- `-check-all` forces re-checking referenced theories, and `easycrypt why3config` configures SMT provers (`easycrypt.project` pins e.g. `provers = CVC5@1.1`, `provers = Z3@4.16`).
- Exact formatting of all `[error-...]` codes in the pinned EasyCrypt release: `UNVERIFIED` until live capture in Phase C.

---

## 6. Known Soundness / Diagnostic Bugs & Required ProofOven Adapter Guards

### Documented EasyCrypt Soundness Bugs (`github.com/EasyCrypt/easycrypt`)

1. **Clone Subtype Override Soundness Bug (PR `#1062`):** Overriding subtypes or polymorphic operators during `clone` dropped constraints/type parameters, allowing unsound proofs (related fixes: PR `#1045`, `#1069`).
2. **`fel` (Failure Event Lemma) Memory Binding Soundness Bug (PR `#1091`):** Postcondition memory bounds in `fel` were insufficiently constrained, permitting unsound probability escapes (`"Use memory bound by Pr in fel post"`).
3. **Memory Aliasing & Program-Logic Memory Binding (PR `#789`, `#816`, `#817`, `#820`, `#833`):** Historical soundness risks in memory-dependent program logic formulas and `ecall`, requiring a major rewrite to make program logic formulas memory-agnostic and explicitly expose memory bindings.
4. **SMT Translation Soundness Bugs (PR `#782`, `#1068`):**
   - PR `#782`: Incorrect abstraction of non-translatable EasyCrypt expressions when lowering to Why3/SMT could weaken/corrupt VCs and allow invalid goals to close.
   - PR `#1068`: Quotient `repr`/`pi` had to be kept opaque to SMT to avoid unsound SMT reasoning.
5. **Module System / Sub-Module Updates & Functor Restrictions (PR `#1086`, `#1104`; open tracking issues `#1175`, `#1234`, `#1235`):** Module updates on sub-modules / applied functors and module-aliasing restrictions could allow access beyond declared interfaces.
6. **Eager / Lazy Swap Frame Soundness Bug (PR `#1097`):** `fun-abs` in `eager` failed to check that the swapped statement did not modify `glob A` (adversary global state).

### Required ProofOven Adapter Guards

1. **Mandatory Static Audit for `admit`, `admitted`, and `axiom` (Lexical/AST, Not Exit Code):**
   - Never treat EasyCrypt exit code `0` as `PROVED`. Parse/tokenize the generated `.ec` file AND every transitive imported local `.ec`/`.eca` theory to reject any `admit` or `admitted`, and verify every `axiom` matches an explicitly catalogued assumption in `std.assump` (otherwise emit `ADMITTED(listed)`).
2. **Pin EasyCrypt Commit/Tag + SMT Prover Versions & Run Multi-Prover Cross-Checks:**
   - Pin an EasyCrypt release strictly **after** PRs `#782`, `#789`, `#1062`, `#1068`, `#1086`, `#1091`, `#1097` (e.g., `r2026.05+`).
   - Pin exact Why3, Z3, cvc5, and Alt-Ergo versions in `easycrypt.project` and disallow unpinned solver discovery.
3. **Conservative Generated-Fragment Guards:**
   - Do **not** generate subtype clone overrides (`#1062`), quotient-exposed SMT goals (`#1068`), or nested functor module-alias updates (`#1086`, `#1175`/`#1234`/`#1235`) in ProofOven's EasyCrypt exporter.
   - Always emit explicit adversary memory restrictions `{ -G, -Oracle, ... }` on abstract adversary modules and verify disjointness.
4. **O12 Sanity Checks:**
   - Emit negative-control / vacuity checks (e.g., verify preconditions are satisfiable and that `false` is not derivable from emitted axioms via a short SMT sanity lemma) and test configuration invariance across solver sets (Z3 vs. cvc5 vs. Alt-Ergo).

---

## 7. Standard Benchmarks, Upstream Suites & Licenses

| Repository / Suite | License | Notable Benchmarks & Reusable Cross-Check Targets |
|---|---|---|
| **EasyCrypt** (`github.com/EasyCrypt/easycrypt`) | **MIT** | `examples/` (IND-CPA, ElGamal, PRP/PRF switching, `examples/MEE-CBC/` MAC-then-Encrypt CBC, `examples/cost/` expectation/complexity proofs) and `tests/` regression suite. |
| **Why3** (SMT bridge dependency) | **LGPL-2.1** | Invoked as a separate external process only (never linked/vendored). |
| **Jasmin** (`github.com/jasmin-lang/jasmin`) | **MIT** | ChaCha20, Poly1305, Gimli (`research/almeida2019_jasmin_last_mile.pdf`), vectorized x86-64/ARMv7/RISC-V crypto. |
| **Formosa Libjade / ML-KEM** (`github.com/formosa-crypto/formosa-libjade`, absorbing `formosa-mlkem`) | **CC0-1.0 OR Apache-2.0** | Machine-checked EasyCrypt functional correctness + `KEM-IND-CCA` security proof of Jasmin ML-KEM-768/1024 (FIPS 203), deployed in Signal (`research/arranzolmos2025_jasmin_mlkem.pdf`). |

**Licensing note:** EasyCrypt itself is **MIT**, Jasmin is **MIT**, and `formosa-libjade` is **CC0-1.0 / Apache-2.0**; however, its mandatory SMT bridge **Why3** is **LGPL-2.1** and some SMT provers vary in license (Z3: MIT; cvc5: BSD-3-Clause; Alt-Ergo: Apache-2.0 / OCamlPro non-commercial for some builds). Per §5.4, ProofOven invokes EasyCrypt + Why3 + SMT solvers strictly as external user/CI processes and never vendors upstream code.

---

## 8. Exact Recommendation for ProofOven

- **Role (Optional Cross-Check & Export Target — NEVER a Push-Button Default, §5.4):**
  - EasyCrypt is an **interactive** proof assistant; per §5.4, *"EasyCrypt is interactive and is never a push-button default."*
  - Use EasyCrypt as an **optional computational cross-check / export backend** (`oven export --target easycrypt`) on the shared computational game-hopping fragment (IND-CPA, IND-CCA, Encrypt-then-MAC, ElGamal/DDH, PRF/PRP, MEE-CBC, FO/ML-KEM style reductions) for O4 differential validation against ProofOven's `CoreV3` Lean kernel.
- **What ProofOven should ADOPT conceptually:**
  1. **Explicit memory-access restrictions (`{ -G }`)** on universally quantified adversaries — directly mirroring EasyCrypt's module-restriction discipline inside ProofOven's `CoreV3` / `GameIr` state-isolation checks.
  2. **Separation of HL / pHL / pRHL / eHL proof obligations:** Distinguish lossless deterministic equivalence (`equiv`), exact probability bounds (`phoare` / bad-event `fel`), and resource/query cost bounds (`ehoare`).
  3. **Jasmin-style game-hopping for implementation refinement:** Long-term, EasyCrypt's reference-to-optimized equivalence methodology (`almeida2019`) and Rocq's ITree compiler preservation (`arranzolmos2025`) show how ProofOven specs can connect to low-level code without enlarging the core security TCB.
- **What ProofOven should NOT adopt:**
  - Do **not** follow EasyCrypt's hard-coded OCaml TCB or unverified SMT-trust model for ProofOven's primary computational verdicts; keep ProofOven's primary computational TCB inside the Lean 4 kernel (`CoreV3`), using EasyCrypt strictly as an external cross-check with mandatory `admit`/`admitted`/`axiom` auditing.
