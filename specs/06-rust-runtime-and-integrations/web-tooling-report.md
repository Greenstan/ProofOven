# ProofOven Module 6 — Comprehensive Open-Source Web Tooling Report

> **Purpose:** Map the existing open-source cryptographic verification, specification DSL, fast Rust execution, solver/e-graph, and cryptanalysis landscape so ProofOven **reuses and wraps best-in-class engines** instead of reinventing decades of research infrastructure.  
> **Scope:** 49+ tools, libraries, crates, and solvers across 5 core categories.  
> **Status:** Research Snapshot (December 2026). All licenses noted below should be re-verified at exact pinned commit/tag via `cargo-deny` / SPDX scan before shipping binaries.

---

## 1. Verdict Taxonomy

Every cataloged tool receives exactly one primary architectural verdict for ProofOven:

| Verdict | Meaning | Integration Mechanism |
| :--- | :--- | :--- |
| **Reuse** | Direct dependency or first-class native library/backend embedded in ProofOven's core Rust workspace (or primary proof target). | Cargo crate (permissive MIT/Apache-2.0/BSD) or primary output target (Lean 4). |
| **Wrap** | High-value external engine executed behind an isolated adapter (FFI wrapper for permissive C/C++ or subprocess/IPC worker for copyleft/Python/heavy runtimes). | Trait-abstracted backend with timeout, cancellation, caching, and provenance records. |
| **Benchmark** | Strong reference tool, oracle, or alternative solver used to cross-validate ProofOven outputs, generate regression baselines, or offer optional power-user plugins. | Optional CLI feature / CI differential test suite; not required for default install. |
| **Skip** | Superseded, tightly coupled to an incompatible ecosystem, proprietary, archived/low-maintenance, or outside ProofOven's core threat/proof model. | Architectural inspiration only; zero runtime or build dependency. |

---

## 2. Executive Summary — Top Recommendations

1. **Primary Verified Proof Target:** **Lean 4 + sliced Mathlib4** powering ProofOven's minimal reactive kernel (`ProofOven.Kernel`), paired with **`Verified-zkEVM/VCVio`** (Apache-2.0 across all three) as an optional bidirectional leaf-interop bridge for reusing verified `ArkLib`/ZK gadgets (`OracleComp`, `simulateQ`, `evalDist`).
2. **Rewrite & Algebraic Proof Engine:** **`egg` / `egglog`** (MIT, pure Rust). Equality saturation replaces brittle ad-hoc simplification loops for algebraic identities, game-hop canonicalization, and ARX/field rewrites.
3. **Solver Portfolio:** **`Bitwuzla`** (MIT, best-in-class bit-vector SMT), **`Z3`** (MIT, general fallback & quantifiers/arithmetic), **`cvc5`** (BSD-3-Clause, cross-checking & strings/datatypes/proof production), **`CaDiCaL`** (MIT, primary CDCL SAT via `rustsat`), and **`HiGHS`** via **`good_lp`** (MIT, primary MILP solver for differential/linear active-S-box search).
4. **Rust Fast-Execution Stdlib:** **`arkworks`**, **`plonky3`**, **`halo2`**, **`curve25519-dalek`**, **`RustCrypto/KEMs` (`ml-kem`)**, **`libcrux`**, **`crypto-bigint`**, and **`num-bigint`** — all permissive (MIT/Apache-2.0/BSD-3-Clause).
5. **Code-Extraction Bridge:** **`Aeneas`** (`Charon` → Lean 4, Apache-2.0) as the primary optional Rust-to-Lean functional verification pipeline, with **`hax`** (MIT/Apache-2.0) evaluated for F\*/Lean/ProVerif multi-backend extraction.
6. **Cryptanalysis & Estimators (Subprocess/IPC Isolated):** **`flatter`** (LGPL-3.0), **`fplll`** (LGPL-2.1+), **`lattice-estimator`** (LGPL-3.0+, SageMath/Python), **`CASCADA`** (MIT), **`CryptoSMT`** (MIT), **`CLAASP`** (GPL-3.0, IPC benchmark), **`msolve`** (GPL-2.0+, IPC), **`FLINT`** (LGPL-3.0+, IPC/optional dynamic link), and **`CADO-NFS`** (LGPL-2.1+, IPC).

---

## 3. Category A — Cryptographic Proof Assistants & Verifiers

### 3.1 Catalog Table

| Tool | URL / Homepage | Language | License | Maturity / Maintenance | Verdict | Rationale for ProofOven |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **Lean 4** | https://github.com/leanprover/lean4 | Lean 4, C++ | Apache-2.0 | Production, very active | **Reuse** | Primary foundational proof kernel and target language for `proofoven-lean-bridge`. Excellent LSP/JSON-RPC tooling and permissive license. |
| **Mathlib4** | https://github.com/leanprover-community/mathlib4 | Lean 4 | Apache-2.0 | Production, very active | **Reuse** | Essential algebra, number theory, finite fields, probability, and measure theory foundation underneath generated proofs. |
| **VCVio** (`Verified-zkEVM/VCVio`) | https://github.com/Verified-zkEVM/VCVio | Lean 4 | Apache-2.0 | Active research / growing production ZK ecosystem | **Reuse** *(interop bridge)* | Best-fit Lean 4 library for stateless/single-oracle game proofs (`OracleComp`, `simulateQ`, `evalDist`). Integrated via `ProofOven.Interop.VCVio` alongside our primary reactive `ProofOven.Kernel` (`StatePkg`). |
| **EasyCrypt** | https://github.com/EasyCrypt/easycrypt | OCaml | MIT / CeCILL-C *(note: `easycrypt.opam` lists CeCILL-C; repo notes MIT transition — pin & verify)* | Mature, active (industry & academic standard) | **Wrap** *(optional)* / **Benchmark** | Gold standard for relational game-based pRHL proofs. Too heavy to embed as primary kernel, but ideal as a secondary verification target and proof-automation benchmark. |
| **EasyUC** | https://github.com/easyuc/EasyUC | OCaml (EasyCrypt DSL) | Academic / check repo root LICENSE | Research prototype, niche | **Skip** | Heavy UC boilerplate tied specifically to EasyCrypt internals. Study its message-passing/UC composition patterns rather than depending on it. |
| **EasyPQC** | EasyCrypt extension (IACR / community branches around EasyCrypt) | OCaml | Inherits EasyCrypt terms *(verify artifact)* | Research extension | **Skip** | Specialized post-quantum extension of EasyCrypt; ProofOven targets Lean 4 as its unified base (and wraps `qrhl-tool` if quantum Hoare logic is explicitly requested). |
| **qrhl-tool** | https://github.com/dominique-unruh/qrhl-tool | Scala, Isabelle, SML | MIT *(per author ecosystem; verify root file)* | Mature academic tool, moderate activity | **Wrap** *(optional)* | Uniquely strong for Quantum Relational Hoare Logic (QROM / post-quantum security proofs). Isolate behind an optional CLI/subprocess adapter for PQC QROM obligations. |
| **QHLProver** | Isabelle AFP (`QHLProver`); mirrors e.g. https://github.com/marco-lewis/QHLProverCNOT | Isabelle/HOL | BSD-3-Clause (AFP standard) | Academic / archived AFP entry | **Skip** | Focused on general quantum program correctness in Isabelle; superseded for crypto QROM game-hopping by `qrhl-tool` and future Lean 4 quantum libraries. |
| **CertiCrypt** | https://github.com/EasyCrypt/certicrypt | Coq (Rocq) | Historical academic ("Other") | Legacy / superseded | **Skip** | Foundational predecessor to EasyCrypt; unmaintained relative to EasyCrypt and SSProve. |
| **SSProve** | https://github.com/SSProve/ssprove | Coq / Rocq (MathComp) | MIT | Active academic framework | **Benchmark** | Best-in-class mechanization of State-Separating Proofs (SSP). Great design blueprint for ProofOven's modular game/package composition IR, even though we emit Lean 4 (`VCVio`). |
| **IPDL** | https://github.com/ipdl/ipdl | Coq *(also Maude variant `kristinas/IPDL-Maude`)* | MIT | Active research | **Skip** | Interesting equational/simulation-based logic for composable protocols; study its rewrite axioms for `proofoven-rewrite`, but avoid pulling in a Coq dependency. |
| **CryptHOL** | https://www.isa-afp.org/entries/CryptHOL.html | Isabelle/HOL | BSD-style (AFP) | Mature, stable | **Benchmark** | Clean foundational game-based crypto in higher-order logic (coinductive/probabilistic). Useful comparison baseline for `VCVio` semantics and probability lemmas. |
| **Squirrel** | https://github.com/squirrel-prover/squirrel-prover | OCaml | MIT | Active academic | **Benchmark** | Computationally complete symbolic attacker (Bana-Comon logic) for stateful/symmetric protocols. Strong reference for automated computational protocol tactics. |
| **CryptoVerif** | https://bblanche.gitlabpages.inria.fr/CryptoVerif/ | OCaml | CeCILL-B (BSD-style) | Very mature, active (used on TLS 1.3, Signal, WireGuard) | **Wrap** *(optional)* | Automated computational-model protocol verifier (game transformations + advantage bounds). Huge complementary value via subprocess for protocol-level checks. |
| **ProVerif** | https://bblanche.gitlabpages.inria.fr/proverif/ (`gitlab.inria.fr`) | OCaml | GPL-2.0-or-later *(some mirrors bundle GPL-3.0)* | Very mature, active | **Wrap** *(GPL subprocess)* | Industry workhorse for symbolic (Dolev-Yao) protocol verification. Strictly subprocess-isolated due to GPL license; great fast sanity check before computational proofs. |
| **Tamarin** | https://github.com/tamarin-prover/tamarin-prover | Haskell | GPL-3.0 | Very mature, active | **Wrap** *(GPL subprocess)* | Unmatched for complex stateful/equational Dolev-Yao protocols (5G, Noise, TLS). Run via isolated CLI worker to find symbolic attacks/counterexample traces. |
| **Verifpal** | https://github.com/symbolicsoft/verifpal | Rust *(rewritten from Go)* | GPL-3.0 | Active, usability-focused | **Skip** *(or optional GPL CLI)* | Nice lightweight syntax and active-attacker UX, but weaker expressive power than ProVerif/Tamarin. Study its ergonomic protocol modeling UX; GPL-3.0 precludes direct crate embedding. |

### 3.2 Key Architectural Takeaways (Category A)

- **Why Lean 4 + Mathlib4 + `VCVio` instead of Coq or EasyCrypt?**
  - **Unified TCB & ecosystem:** One permissive (Apache-2.0) proof assistant covers algebraic theorems (Mathlib4), game-based oracle proofs (`VCVio`), and Rust code extraction (`Aeneas`).
  - **Tooling ergonomics:** Lean 4's server protocol, incremental `.olean` compilation, and active developer community integrate far more cleanly with a Rust IDE/GUI backend than Isabelle/JVM or legacy Coq/OPAM stacks.
  - **Keep protocol verifiers optional & decoupled:** Wrapping **ProVerif**, **Tamarin**, and **CryptoVerif** as optional subprocess checkers lets ProofOven catch shallow Dolev-Yao or computational protocol bugs in seconds *before* users invest in full Lean 4 proof construction.

---

## 4. Category B — Crypto Spec DSLs & Code Verification Bridges

### 4.1 Catalog Table

| Tool | URL / Homepage | Language | License | Maturity / Maintenance | Verdict | Rationale for ProofOven |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **Cryptol** | https://github.com/GaloisInc/cryptol | Haskell | BSD-3-Clause | Mature, active (Galois) | **Benchmark** *(optional Wrap)* | Gold-standard bit-accurate DSL for symmetric primitive specs (AES, SHA, Kyber specs). Great reference for ProofOven's bitvector/polynomial spec semantics and differential test-vector import. |
| **SAW** (Software Analysis Workbench) | https://github.com/GaloisInc/saw-script | Haskell | BSD-3-Clause | Mature, active (AWS/Galois) | **Skip** | Heavy LLVM/JVM/Cryptol equivalence harness aimed at verifying C/Java implementations against Cryptol. ProofOven targets Rust codegen → `Aeneas`/`hax` → Lean 4 instead. |
| **hacspec** | https://github.com/hacspec/hacspec | Rust | MIT | Superseded by `hax` | **Skip** | Original verifiable Rust crypto DSL; officially succeeded by `hax`. |
| **hax** | https://github.com/cryspen/hax *(also mirrored/forked e.g. `pereq-dev/hax`)* | Rust, OCaml | MIT OR Apache-2.0 | Active, production-proven (powers `libcrux`) | **Wrap** *(secondary / evaluate)* | Translates a rich subset of Rust to F\*, Lean, ProVerif, and Coq. Strong secondary bridge alongside `Aeneas`, especially for side-channel/secret-independence checks and ProVerif extraction. |
| **Aeneas** (+ **Charon**) | https://github.com/AeneasVerif/aeneas · https://github.com/AeneasVerif/charon | OCaml (`aeneas`), Rust (`charon`) | Apache-2.0 | Active, rapidly maturing | **Wrap** *(primary code-verification bridge)* | Translates safe Rust (via Charon's LLBC IR) into pure functional models in **Lean 4** (plus Coq/F\*/HOL4) with no heap-encoding friction for borrow-checked crypto code. Ideal pairing with ProofOven's Lean 4 core. |
| **Jasmin** | https://github.com/jasmin-lang/jasmin | OCaml | MIT | Mature, active | **Skip** | Assembly-level high-speed crypto language with constant-time proofs (used in libjade). Outside ProofOven's high-level proof & Rust runtime scope. |
| **F\* / HACL\*** | https://github.com/FStarLang/FStar · https://github.com/hacl-star/hacl-star | F\*, OCaml, C | Apache-2.0 (F\*); Apache-2.0 / MIT (HACL\*) | Production, very active | **Skip** *(as proof kernel)* / **Benchmark** | World-class verified C crypto library (used in NSS/Firefox, WireGuard). Avoid adding F\*/Z3-heavy verification toolchain as a core dependency; cross-check reference test vectors. |
| **Fiat-Crypto** | https://github.com/mit-plv/fiat-crypto | Coq (Rocq), Python/C/Rust backends | MIT / Apache-2.0 / BSD-1-Clause | Production, mature | **Benchmark** | Synthesizes provably correct big-integer/prime-field arithmetic (used in BoringSSL, Go). Useful benchmark and inspiration for verified arithmetic codegen. |
| **Vale** | Part of Project Everest / https://github.com/hacl-star/hacl-star | F\* / Vale DSL | Apache-2.0 | Stable, specialized | **Skip** | Verified x86/ARM assembly generator; low-level backend optimization out of scope for ProofOven v1. |

### 4.2 Key Architectural Takeaways (Category B)

- **`Aeneas` vs. `hax`:** Both are permissive (Apache-2.0 / MIT). **Aeneas** excels when ProofOven emits idiomatic, safe, pure-value-returning Rust code and wants clean **Lean 4** theorems without proof-burden explosions. **`hax`** excels when targeting **ProVerif** protocol models or **F\*** secret-independence pipelines (as proven by `libcrux`). ProofOven should standardize its optional Rust codegen on the **intersection subset** compatible with Charon/Aeneas first, and track `hax`'s Lean 4 backend maturity as a pluggable alternative.

---

## 5. Category C — Rust Crypto, ZK, PQC, FHE & MPC Libraries

Used for **fast native execution** (evaluating concrete schemes, generating test vectors, running reference benchmarks, and backing ProofOven's executable standard library).

### 5.1 Catalog Table

| Tool / Crate | URL / Homepage | Language | License | Maturity / Maintenance | Verdict | Rationale for ProofOven |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **arkworks** (`ark-ff`, `ark-ec`, `ark-poly`, `ark-r1cs-std`, `ark-groth16`, etc.) | https://github.com/arkworks-rs | Rust | MIT OR Apache-2.0 | Production, very active | **Reuse** | Primary Rust stdlib foundation for finite fields, elliptic curves, pairings, polynomials, and R1CS/zkSNARK execution inside `proofoven-eval`. |
| **halo2** | https://github.com/zcash/halo2 | Rust | MIT OR Apache-2.0 | Production, active (ecosystem forks like PSE `halo2`) | **Benchmark** *(optional feature)* | Leading Plonkish arithmetization & lookup-argument system. Include behind an optional Cargo feature for ZK circuit export/benchmarking rather than forcing into core eval. |
| **Plonky3** | https://github.com/Plonky3/Plonky3 | Rust | MIT OR Apache-2.0 | Very active, modern STARK/FRI toolkit | **Reuse** *(optional feature)* | Fast small-field (Goldilocks, BabyBear, Mersenne31) arithmetic, MDS/Poseidon2 hashes, and FRI/STARK building blocks. Strong SIMD-friendly execution backend for modern ZK specs. |
| **bulletproofs** | https://github.com/dalek-cryptography/bulletproofs | Rust | MIT | Feature-complete, low-activity maintenance mode | **Skip** *(or Benchmark)* | Range proofs are stable, but R1CS API remains experimental and repo activity is low. Use `arkworks` / `curve25519-dalek` directly unless exact compatibility is needed. |
| **curve25519-dalek** | https://github.com/dalek-cryptography/curve25519-dalek | Rust | BSD-3-Clause | Production, actively maintained | **Reuse** | De facto pure-Rust standard for Curve25519, Ed25519, and prime-order Ristretto255 with SIMD backends (AVX2/IFMA/NEON). |
| **pqcrypto** | https://github.com/rustpq/pqcrypto | Rust + C (`PQClean`) | MIT OR Apache-2.0 | Active | **Benchmark** | Convenient Rust bindings to PQClean reference implementations. Useful for differential vector checking; prefer pure-Rust `ml-kem`/`libcrux` for core stdlib to avoid C build complexity. |
| **liboqs** | https://github.com/open-quantum-safe/liboqs | C | MIT | Very mature, active (Linux Foundation / OQS) | **Benchmark** *(optional Wrap)* | Broadest catalog of PQC KEMs and signatures (research + NIST standards). Wrap only as an optional differential-testing/benchmark oracle due to C/CMake footprint and non-constant-time warnings on prototype schemes. |
| **ml-kem** (`RustCrypto/KEMs`) | https://github.com/RustCrypto/KEMs | Rust | MIT OR Apache-2.0 | Active, modern pure-Rust (`no_std`) | **Reuse** | Clean, auditable pure-Rust FIPS 203 (ML-KEM) implementation fitting naturally into ProofOven's PQC stdlib. |
| **libcrux** (`libcrux-ml-kem`, `libcrux-ml-dsa`, etc.) | https://github.com/cryspen/libcrux | Rust (verified via `hax`/F\*) | MIT OR Apache-2.0 | Active, formally verified | **Reuse** *(flagship PQC reference)* | Uniquely aligned with ProofOven's mission: production-speed pure Rust verified with `hax`/F\*. Ideal executable reference for ML-KEM and ML-DSA. |
| **tfhe-rs** | https://github.com/zama-ai/tfhe-rs | Rust | **BSD-3-Clause-Clear** *(no patent grant; verify commercial terms)* | Production, very active (Zama) | **Wrap** *(optional feature, license-gated)* | Leading pure-Rust TFHE library for encrypted boolean/integer ops. Keep behind a non-default Cargo feature (`fhe-tfhe`) because of **BSD-3-Clause-Clear** patent/commercial nuances. |
| **MP-SPDZ** | https://github.com/data61/MP-SPDZ | C++, Python | LGPL-3.0 *(verify specific protocol modules)* | Mature, active (academic MPC benchmark standard) | **Wrap** *(IPC subprocess)* | Comprehensive MPC protocol benchmarking suite (SPDZ, Shamir, replicated, garbled circuits). Strictly isolate via subprocess/IPC due to C++ build weight and LGPL-3.0. |
| **rug** (GMP/MPFR/MPC wrapper) | https://crates.io/crates/rug | Rust wrapping C (GMP/MPFR/MPC) | **LGPL-3.0+** | Mature, very fast | **Skip** *(default)* / **Wrap** *(optional LGPL feature)* | Fastest arbitrary-precision arithmetic, but **LGPL-3.0+** and C library linkage complicate static permissive distribution. Enable only as an opt-in backend feature or inside isolated worker binaries. |
| **flint3-sys** / **FLINT** bindings | https://github.com/lairez/flint3-sys · https://github.com/flintlib/flint | Rust FFI → C | MIT wrapper; **LGPL-3.0+** C library | Active | **Wrap** *(isolated worker)* | Unrivaled polynomial, finite-field, and number-theory performance. Isolate inside a separate GPL/LGPL-compatible worker binary or dynamic-link opt-in feature (see Category E). |
| **crypto-bigint** *(bonus)* | https://github.com/RustCrypto/crypto-bigint | Rust | MIT OR Apache-2.0 | Production, active | **Reuse** | Constant-time, `no_std`, fixed-width modular arithmetic for cryptographic stdlib primitives. |
| **num-bigint** *(bonus)* | https://github.com/rust-num/num-bigint | Rust | MIT OR Apache-2.0 | Mature, very active | **Reuse** | Default permissive arbitrary-precision integer fallback for symbolic/eval code when GMP/FLINT worker is disabled. |
| **malachite** *(bonus)* | https://malachite.rs | Rust | **LGPL-3.0-only** | Active, very fast pure-Rust bignum | **Skip** *(default)* | Pure Rust and faster than `num-bigint`, but `LGPL-3.0-only` (translated from GMP/FLINT/MPFR). Same distribution friction as `rug` without C ecosystem maturity. |

---

## 6. Category D — Solvers, E-Graphs & Symbolic Engines

### 6.1 Catalog Table

| Tool / Crate | URL / Homepage | Language | License | Maturity / Maintenance | Verdict | Rationale for ProofOven |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **egg** | https://github.com/egraphs-good/egg | Rust | MIT | Production, mature | **Reuse** | Proven, pure-Rust e-graph & equality saturation library. Ideal for algebraic rewriting, game-hop canonicalization, and minimal-cost expression extraction inside `proofoven-rewrite`. |
| **egglog** | https://github.com/egraphs-good/egglog | Rust | MIT | Active, rapidly maturing | **Reuse** | Combines e-graphs + Datalog/relational queries + types/lattice analyses. Ideal for multi-sorted crypto IR rewriting, congruence closure with side conditions, and proof-producing analyses. |
| **Z3** (`z3` / `z3-sys`) | https://github.com/Z3Prover/z3 | C++ (Rust bindings on crates.io) | MIT | Production, industry standard | **Wrap** *(FFI or worker IPC)* | Best general-purpose SMT solver (NIA/LIA/arrays/quantifiers/tactics). Run via a worker pool (or feature-gated FFI) for timeout/OOM isolation and deterministic replay. |
| **cvc5** (`cvc5-rs`) | https://github.com/cvc5/cvc5 · https://github.com/cvc5/cvc5-rs | C++ (Rust bindings) | BSD-3-Clause *(watch optional GPL deps like libpoly/CLN if enabled!)* | Production, very active | **Wrap** *(IPC / optional FFI)* | Exceptional proof production (Alethe/LFSC checkable in Lean 4!), nonlinear arithmetic, strings, and datatypes. Essential cross-checker against Z3 and potential SMT-to-Lean proof certificate source. |
| **Bitwuzla** (`bitwuzla-sys`) | https://github.com/bitwuzla/bitwuzla | C++ / C | MIT | Production, SMT-COMP champion for BV/FP/arrays | **Wrap** *(primary BV solver)* | Fastest open-source bit-vector SMT solver (dominates ARX, S-box, differential/linear constraint queries). Primary backend for bit-level cryptographic verification and trail search. |
| **CaDiCaL** (`rustsat-cadical` / `cadical`) | https://github.com/arminbiere/cadical | C++ | MIT | Production, SAT Competition champion | **Wrap** *(via `rustsat`)* | Premier incremental CDCL SAT solver with IPASIR/assumptions and proof logging (DRAT/LRAT). Primary SAT backend for CNF encodings of differential/linear/algebraic attacks. |
| **Kissat** | https://github.com/arminbiere/kissat | C | MIT | Production, SAT Competition champion | **Wrap** *(subprocess, non-incremental)* | Fastest non-incremental SAT solver for one-shot hard cryptographic CNF benchmarks (e.g., full-round differential refutation, cube-and-conquer). |
| **varisat** | https://github.com/jix/varisat | Rust | MIT OR Apache-2.0 | Stable, low activity | **Benchmark** *(optional pure-Rust fallback)* | Useful pure-Rust CDCL solver for WASM/zero-C++ builds and lightweight unit tests, though significantly slower than CaDiCaL/Kissat on hard crypto instances. |
| **rustsat** *(bonus)* | https://github.com/chrjabs/rustsat | Rust | MIT | Active, clean design | **Reuse** | Unified Rust SAT encoding library (CNF/PB/MaxSAT/cardinality constraints + solver traits for CaDiCaL/Kissat/etc.). Saves reimplementing Tseitin & sequential-counter encoders. |
| **HiGHS** (`good_lp` / `highs`) | https://github.com/ERGO-Code/HiGHS · https://github.com/rust-or/good_lp | C++ (Rust bindings) | MIT | Production, very active (leading OSS LP/MIP solver) | **Reuse** / **Wrap** | Best permissive open-source MILP/LP solver. Primary engine for active S-box counting, impossible-differential, boomerang, and division-property MILP models (Sun et al. style). |
| **SCIP** | https://github.com/scipopt/scip | C | **Apache-2.0** *(since v8.0.3+; ≤8.0.2 was ZIB Academic)* | Production, mature | **Benchmark** *(optional Wrap)* | Strong MINLP/MILP solver where nonlinear constraints or custom branching rules outperform HiGHS. Keep optional due to heavier C build/linking complexity. |
| **Gurobi** | https://www.gurobi.com/ | C/C++ | **Proprietary / Commercial** | Industry gold standard (speed) | **Benchmark** *(opt-in external adapter)* | Noticeably faster than OSS solvers on massive cryptographic MILP models. Never bundle; expose an optional `good_lp`/MPS-file external runner for users who hold their own academic/commercial license. |

### 6.2 Key Architectural Takeaways (Category D)

- **Layered Solver Portfolio Strategy:** Route each obligation to the engine that dominates its theory rather than forcing everything through Z3:
  1. Algebraic / equational identities & game hops → **`egg` / `egglog`** (sub-millisecond, proof-traceable).
  2. Bit-vector / ARX / S-box SAT-modulo-theories → **`Bitwuzla`** (primary), cross-checked with **`Z3` / `cvc5`**.
  3. Incremental CNF / cardinality / MaxSAT trails → **`rustsat` + `CaDiCaL`** (with **`Kissat`** for hard one-shot solves).
  4. Active S-box / division property / impossible-differential MILP → **`good_lp` + `HiGHS`** (with optional MPS export to **SCIP** or user-licensed **Gurobi**).
  5. Proof-producing SMT certificates for Lean 4 → **`cvc5`** (checkable proof format) validated in **`Lean 4`** so solvers stay outside ProofOven's Trusted Computing Base (TCB)!

---

## 7. Category E — Cryptanalysis & Complexity Estimators

### 7.1 Catalog Table

| Tool / Library | URL / Homepage | Language | License | Maturity / Maintenance | Verdict | Rationale for ProofOven |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **CLAASP** | https://github.com/Crypto-TII/claasp | Python, C, SageMath | **GPL-3.0** | Active (TII Crypto Research Center) | **Wrap** *(GPL IPC worker)* / **Benchmark** | Rich automated symmetric-primitive analysis suite (component graphs, differential/linear/algebraic/impossible-diff/MILP/SAT tests, NIST STS). Heavy Python/Sage stack + GPL-3.0 → strictly isolate as optional IPC worker & benchmark oracle. |
| **CASCADA** | https://github.com/ranea/CASCADA | Python | MIT | Active academic | **Benchmark** *(and design reference)* | Automated search for differential, linear, RX, and related-key distinguishers using bit-vector SMT solvers (`PySMT`). Great template for ProofOven's native Rust SMT trail-builder in `proofoven-cryptanalysis`. |
| **CryptoSMT** | https://github.com/kste/cryptosmt | Python | MIT | Mature, well-known (low-moderate activity) | **Benchmark** | Classic SMT/SAT tool (STP/Boolector/CryptoMiniSat) for differential/linear trails of Simon, Speck, Ascon, Gimli, etc. Perfect regression suite for verifying ProofOven's native trail probabilities. |
| **YAARX** | https://github.com/vesselinux/yaarx | C / Python | Academic / CC-style docs *(verify exact code license before any redistribution)* | Legacy / research toolkit | **Skip** *(reference formulas only)* | Classic toolkit for ARX differential probability formulas (`xdp+`, `adp+`, Lipmaa–Moriai). Re-implement the published exact theorems cleanly in Rust (`proofoven-cryptanalysis`) with unit tests and Lean 4 proofs. |
| **lattice-estimator** (Albrecht) | https://github.com/malb/lattice-estimator | Python / SageMath | **LGPL-3.0+** | Gold standard, very active | **Wrap** *(IPC subprocess)* | Industry-standard concrete security estimator for LWE, SIS, NTRU, and lattice-based PQC schemes (used in NIST PQC standardization). Do **not** fork/rewrite hastily — wrap it via a version-pinned Python/Sage IPC worker with deterministic caching, while gradually adding fast pure-Rust asymptotic screening sweeps. |
| **fplll** | https://github.com/fplll/fplll | C++ | **LGPL-2.1+** | Very mature, industry standard | **Wrap** *(IPC worker / opt-in dynamic link)* | Core LLL/BKZ/SVP/CVP lattice reduction engine (used by SageMath and G6K). Strictly isolate in worker process due to LGPL-2.1+ and C++ GMP/MPFR deps. |
| **flatter** | https://github.com/keeganryan/flatter | C++ | **LGPL-3.0** *(portions BSD)* | Active, widely adopted | **Wrap** *(IPC worker)* | Dramatically faster modern lattice reduction for high-dimensional/large-entry bases (complements `fplll`). Run via isolated CLI/IPC worker with JSON/basis-matrix streaming. |
| **msolve** | https://github.com/algebraic-solving/msolve | C (OpenMP) | **GPL-2.0+** | Very active, state-of-the-art | **Wrap** *(GPL IPC worker)* | Fastest open-source F4/Gröbner-basis and polynomial-system solver (crucial for algebraic cryptanalysis of ZK-friendly hashes like Poseidon/Rescue/Anemoi). GPL-2.0+ → strictly subprocess-isolated. |
| **SageMath** | https://github.com/sagemath/sage | Python, Cython, C/C++ | **GPL-3.0+** | Very mature, massive | **Wrap** *(optional external GPL runtime)* | Required runtime host for `lattice-estimator` and advanced computer algebra fallback. Never bundle inside core installer; detect/manage as an optional external environment (conda/pixi/uv/system). |
| **FLINT** | https://github.com/flintlib/flint | C | **LGPL-3.0+** *(historically LGPL-2.1+)* | Production, very active (now includes Arb/Calcium/Antic) | **Wrap** *(isolated worker / opt-in dynamic link)* | Unrivaled fast exact arithmetic, polynomial factorization, resultant, lattice/Hermite normal form, and ball arithmetic (Arb). Power-up backend for `proofoven-cryptanalysis` algebraic routines. |
| **CADO-NFS** | https://gitlab.inria.fr/cado-nfs/cado-nfs *(GitHub mirror: `cado-nfs/cado-nfs`)* | C, C++, Python | **LGPL-2.1+** | Production, world-record NFS tool | **Wrap** *(optional IPC subprocess)* | Complete Number Field Sieve implementation for integer factoring and finite-field DLP concrete experiments. Isolate as an optional long-running batch job backend. |

---

## 8. Cross-Cutting Recommendations & Gaps Identified

1. **No Existing Tool Combines All 4 Pillars:**
   - Game-based proofs (`VCVio`, `EasyCrypt`), Rust fast execution (`arkworks`, `libcrux`), algebraic/e-graph rewriting (`egg`/`egglog`), and automated cryptanalysis (`HiGHS`/`Bitwuzla`/`lattice-estimator`/`msolve`) live in siloed ecosystems (Lean, OCaml, Python/Sage, C++).
   - **ProofOven's unique value** is a single **incremental Rust core (`Salsa` + typed IR)** that unifies specification, fast evaluation, automated attack search, and certified proof emission without reimplementing the heavy engines underneath.
2. **Watch `cvc5` Optional Dependencies:** While `cvc5` itself is BSD-3-Clause, compiling it with optional GPL libraries (e.g., CLN/libpoly configs or GLPK) can taint license compliance. Always build/ship `cvc5` with verified permissive flags (or run it out-of-process).
3. **Zero-Friction Pure-Rust Default Install vs. Power-User Packs:**
   - **Tier 0 (Default, 100% permissive Rust, zero external C/Python deps):** `arkworks`, `curve25519-dalek`, `ml-kem`, `libcrux`, `egg`/`egglog`, `rustsat`, `num-bigint`, `crypto-bigint`, `rayon`, `salsa`.
   - **Tier 1 (Bundled permissive C++ solver pack, MIT/BSD):** `Bitwuzla`, `Z3`, `cvc5`, `CaDiCaL`, `Kissat`, `HiGHS` (plus `Lean 4` via `elan` for proof checking).
   - **Tier 2 (Optional out-of-process IPC packs — LGPL/GPL/Sage/Commercial):** `lattice-estimator` + `SageMath`, `flatter`, `fplll`, `G6K`, `cuso`, `msolve`, `FLINT`, `CLAASP`, `ProVerif`, `Tamarin`, `CryptoVerif`, `MP-SPDZ`, `CADO-NFS`, `tfhe-rs` (feature flag), `Gurobi` (user-supplied license).

---

## 9. Addendum — High-ROI Modern CAC, Lean 4 & Cryptanalysis Ecosystems (2023–2026 Survey)

| Tool / Library | URL | License | Verdict | Strategic Value for ProofOven |
| :--- | :--- | :--- | :---: | :--- |
| **AWS `SampCert`** | https://github.com/leanprover/SampCert | Apache-2.0 | **Reuse** *(Lean layer)* | Battle-tested Lean 4 verified discrete Gaussian/Laplace & rejection-sampling lemmas (powers AWS Clean Rooms DP) — directly reusable for ML-DSA/Falcon rejection sampling & DP bounds. |
| **`CompPoly` + `ArkLib` + `Clean`** | https://github.com/Verified-zkEVM/ArkLib · `CompPoly` · `clean` | Apache-2.0 / MIT | **Reuse** *(optional ZK pack)* | Solves Mathlib's `noncomputable Polynomial` trap (`CompPoly`) and provides off-the-shelf Lean 4 IOP/FRI/sumcheck/Fiat–Shamir formalizations alongside `VCVio`. |
| **`ufmg-smite/lean-smt`** | https://github.com/ufmg-smite/lean-smt | Apache-2.0 | **Reuse** *(Lean tactic)* | Reconstructs `cvc5` SMT proofs inside the Lean 4 kernel so SMT side-condition discharges stay 100% outside the TCB. |
| **`ProofFrog` (`FrogLang`)** | https://github.com/ProofFrog/ProofFrog | MIT | **Benchmark** *(UX reference)* | Closest modern UX cousin (pseudocode game-hopping + `cryptocode` export, though with an unverified Python TCB). Benchmark ProofOven's authoring ergonomics against it. |
| **`Owl` / `OwlC`** & **`Lilac` / `Clutch` / `Foxtrot`** | https://github.com/secure-foundations/owl · https://github.com/logsem/clutch | MIT | **Design Blueprint** | `Owl` inspires ProofOven's Phase-3 fast info-flow pre-pass for standard KEM/AEAD/MAC hops; `Clutch`/`Foxtrot` inspire `StatePkg` presampling tapes for asynchronous lazy/eager coin coupling. |
| **`Autoguess`, `Zero` & `TAGADA`** | https://github.com/hadipourh/autoguess · `hadipourh/zero` | MIT / Academic | **Design Blueprint / Benchmark** | Extends symmetric trail search to outer key-recovery + key-bridging (`Autoguess`/`Zero`) and word-level abstraction-refinement (`TAGADA`) for wide SPNs. |
| **`cuso`** *(CRYPTO'23)* & **`G6K`** *(EUROCRYPT'19)* | https://github.com/keeganryan/cuso · https://github.com/fplll/g6k | LGPL-3.0 / GPL-2.0 | **Wrap** *(Tier-2 IPC)* | `cuso` automates multivariate Coppersmith shift lattices on top of `flatter`; `G6K` extends concrete lattice reduction via pump-and-sieve beyond `fplll`'s $\beta \approx 60$ enumeration cliff. |
| **`CryptographicEstimators` (TII)** | https://github.com/Crypto-TII/CryptographicEstimators | Apache-2.0 | **Wrap / Reuse** | Permissive PQC concrete estimators for Code-based (SD/Rank-SD/HQC/McEliece), MQ, LPN, and PKP alongside `malb/lattice-estimator`. |
| **`Picus`** & **`zksecurity/zkbugs`** | https://github.com/Veridise/Picus · https://github.com/zksecurity/zkbugs | MIT | **Design Blueprint / Benchmark** | `Picus` inspires `UnderConstrainedCircuitDetector` via our existing `cvc5` `QF_FF` backend; `zkbugs` (100+ real ZK exploits) serves as a Phase-3/4 benchmark corpus. |
