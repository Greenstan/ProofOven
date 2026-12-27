# Acknowledgments & Attribution

ProofOven is released under the [MIT License](https://github.com/Greenstan/ProofOven/blob/main/LICENSE) and built on a **strictly permissive core** backed by a Lean 4 certifying kernel. This page records our four-tier dependency and attribution boundary, with upstream links for every project, solver, library, and research framework that powers or inspired ProofOven:

- **Tier 1 (Bundled Permissive Libraries & Submodules):** Permissively licensed crates, Lean libraries, and tooling linked directly into ProofOven (or planned for direct integration).
- **Tier 0 (Clean-Room Implementations Inspired by Research & Open-Source Systems):** Published cryptographic verification frameworks, symbolic protocol provers, and cryptanalysis engines whose papers, algorithms, and semantics inspired ProofOven's clean-room Rust and Lean 4 implementations.
- **Tier 2 (Optional Pantry Pack Integrations — Strict IPC):** External solvers and toolchains invoked exclusively as separate subprocesses over structured IPC (never statically or dynamically linked).
- **Tier 3 (Optional BYOL Commercial / Hardware Interop):** Bring-your-own-license commercial solvers and vendor GPU SDKs interfaced via standard file formats or optional user-supplied runtime adapters.

For the exact machine-extracted inventory of every crate resolved in `compiler/Cargo.lock`, see [`THIRD_PARTY_NOTICES/LICENSES.md`](https://github.com/Greenstan/ProofOven/blob/main/THIRD_PARTY_NOTICES/LICENSES.md) and [`ACKNOWLEDGMENTS.md`](https://github.com/Greenstan/ProofOven/blob/main/ACKNOWLEDGMENTS.md).

---

## 1. Bundled Permissive Libraries & Submodules (Tier 1)

All Tier 1 dependencies are governed by strictly permissive SPDX licenses (enforced in CI via [`compiler/deny.toml`](https://github.com/Greenstan/ProofOven/blob/main/compiler/deny.toml)).

### Equality Saturation, Incremental Compilation, JIT & Compute

| Project | Role in ProofOven | Status | SPDX License |
| :--- | :--- | :--- | :--- |
| [**`egg`**](https://github.com/egraphs-good/egg) · [**`egglog`**](https://github.com/egraphs-good/egglog) | E-graph equality saturation for algebraic/cryptographic rewriting (`proofoven-rewrite`) | Linked (`egg 0.9.5`) / Planned (`egglog`) | `MIT` |
| [**`salsa`**](https://github.com/salsa-rs/salsa) | Incremental, demand-driven query engine for IDE/LSP & compiler passes | Planned | `Apache-2.0 OR MIT` |
| [**`cranelift`**](https://github.com/bytecodealliance/wasmtime/tree/main/cranelift) | Optional native JIT backend for high-throughput protocol/oracle simulation | Optional / Planned | `Apache-2.0 WITH LLVM-exception` |
| [**`wgpu`**](https://github.com/gfx-rs/wgpu) | Cross-platform WebGPU compute backend for parallel cryptanalysis workloads | Feature-gated / Linked | `MIT OR Apache-2.0` |

### Cryptography, Finite Fields & Post-Quantum Primitives

| Project | Role in ProofOven | Status | SPDX License |
| :--- | :--- | :--- | :--- |
| [**`arkworks`**](https://github.com/arkworks-rs) | Finite fields, elliptic curves, pairings (`ark-bls12-381`), and R1CS/SNARK algebra | Linked (`ark-bls12-381`) | `MIT OR Apache-2.0` |
| [**`curve25519-dalek`**](https://github.com/dalek-cryptography/curve25519-dalek) | Constant-time Curve25519 / Ristretto255 group arithmetic | Planned | `BSD-3-Clause` |
| [**RustCrypto**](https://github.com/RustCrypto) (`aes`, `sha2`, `p256`) | Block ciphers, hash functions, and NIST P-256 primitives | Linked (`aes`, `sha2`) / Planned (`p256`) | `MIT OR Apache-2.0` |
| [**`blake3`**](https://github.com/BLAKE3-team/BLAKE3) | Fast cryptographic hashing for content-addressed IR and proof artifacts | Linked | `CC0-1.0 OR Apache-2.0` |
| [**`libcrux`**](https://github.com/cryspen/libcrux) · [**`ml-kem`**](https://github.com/RustCrypto/KEMs) | Formally verified post-quantum ML-KEM / ML-DSA reference implementations | Planned | `Apache-2.0 OR MIT` |

### Embedded Permissive Solvers (SAT & MILP)

| Project | Role in ProofOven | Status | SPDX License |
| :--- | :--- | :--- | :--- |
| [**CaDiCaL**](https://github.com/arminbiere/cadical) · [**`rustsat`**](https://github.com/chrjabs/rustsat) | Permissive CDCL SAT solver & Rust SAT encoding/LRAT proof interface | Bundled default | `MIT` |
| [**HiGHS**](https://github.com/ERGO-Code/HiGHS) | High-performance linear & mixed-integer programming (MILP) solver for differential/linear trail search | Bundled default | `MIT` |

### Lean 4 Certifying Core & Mathematical Libraries

| Project | Role in ProofOven | Status | SPDX License |
| :--- | :--- | :--- | :--- |
| [**Lean 4**](https://github.com/leanprover/lean4) | Trusted proof-checking kernel (`lean/ProofOven/Kernel`, `v4.16.0`) | Active (`lean/`) | `Apache-2.0` |
| [**Mathlib4**](https://github.com/leanprover-community/mathlib4) | Formalized algebra, probability, and finite-field foundations | Planned | `Apache-2.0` |
| [**VCVio**](https://github.com/Verified-zkEVM/VCVio) | Verified Cryptographic Verification in Lean 4 (oracle computations & game-hopping) | Bridged (`EcosystemBridges.lean`) | `Apache-2.0` |
| [**SampCert**](https://github.com/leanprover/SampCert) | Formally verified discrete Gaussian & differential-privacy samplers in Lean 4 | Bridged (`EcosystemBridges.lean`) | `Apache-2.0` |
| [**CompPoly**](https://github.com/Verified-zkEVM/CompPoly) | Computable multivariate polynomials for Lean 4 cryptographic proofs | Bridged (`EcosystemBridges.lean`) | `Apache-2.0` |
| [**ArkLib**](https://github.com/Verified-zkEVM/ArkLib) | Formally verified IOP / SNARK / FRI proof frameworks in Lean 4 | Bridged (`EcosystemBridges.lean`) | `Apache-2.0` |

### Parallelism, CLI, Diagnostics, LSP & Visual Studio UI

| Project | Role in ProofOven | Status | SPDX License |
| :--- | :--- | :--- | :--- |
| [**`rayon`**](https://github.com/rayon-rs/rayon) | Work-stealing data parallelism for simulation & cryptanalysis | Linked | `MIT OR Apache-2.0` |
| [**`pulp`**](https://github.com/sarah-quinones/pulp) | Portable explicit SIMD dispatch for algebraic & lattice kernels | Linked | `MIT` |
| [**`rtrb`**](https://github.com/mgeier/rtrb) | Lock-free single-producer/single-consumer ring buffer for streaming telemetry | Planned | `MIT OR Apache-2.0` |
| [**`clap`**](https://github.com/clap-rs/clap) (`clap_complete`) | Command-line argument parsing and shell completions (`oven` CLI) | Linked | `MIT OR Apache-2.0` |
| [**`ratatui`**](https://github.com/ratatui/ratatui) · [**`crossterm`**](https://github.com/crossterm-rs/crossterm) | Interactive terminal UI dashboard (`oven` TUI) | Linked | `MIT` |
| [**`miette`**](https://github.com/zkat/miette) · [**`ariadne`**](https://github.com/zesterer/ariadne) | Rich span-annotated compiler and proof diagnostics | Planned | `Apache-2.0` · `MIT` |
| [**`tower-lsp`**](https://github.com/ebkalderon/tower-lsp) | Language Server Protocol server for editor integrations | Linked | `MIT OR Apache-2.0` |
| [**Tauri 2**](https://github.com/tauri-apps/tauri) | Native desktop shell for the ProofOven Visual Studio workbench | Active (`studio/`) | `MIT OR Apache-2.0` |

---

## 2. Clean-Room Research Inspirations (Tier 0)

ProofOven's Rust compiler, proof assistant, and cryptanalysis engines are **clean-room implementations** written from scratch in Rust and Lean 4. They do **not** copy or link source code from any GPL, LGPL, or AGPL codebase. We gratefully acknowledge the pioneering research systems, formalisms, and published algorithms that inspired ProofOven's design:

### Computational Security Proofs & Game-Hopping Logics

- [**EasyCrypt**](https://github.com/EasyCrypt/easycrypt) *(Gilles Barthe, Benjamin Grégoire, Pierre-Yves Strub, François Dupressoir, et al.)* — Relational Hoare Logic (pRHL), module-based game-hopping, and concrete security reductions.
- [**CertiCrypt**](https://github.com/EasyCrypt/certicrypt) *(Gilles Barthe, Benjamin Grégoire, Santiago Zanella Béguelin)* — Foundational framework for machine-checked cryptographic proofs in Coq.
- [**SSProve**](https://github.com/SSProve/ssprove) *(Philipp G. Haselwarter, Exequiel Rivas, Antoine Van Muylder, Théo Winterhalter, Carmine Abate, Nikolaj Sidorenco, Cătălin Hriţcu, Kenji Maillard, Bas Spitters)* — Modular state-separating proofs and package algebra.
- [**IPDL**](https://github.com/ipdl/ipdl) *(Gilles Barthe, Xiong Fan, Joshua Gancher, Benjamin Grégoire, Charlie Jacomme, Elaine Shi)* — Interactive Probabilistic Dependency Logic for equational UC-style protocol proofs.
- [**CryptHOL**](https://www.isa-afp.org/entries/CryptHOL.html) *(Andreas Lochbihler, S. Reza Sefidgar, David Basin, Ueli Maurer)* — Shallowly embedded probabilistic relational reasoning and constructive cryptography.
- [**Clutch**](https://github.com/logsem/clutch) *(Simon Oddershede Gregersen, Alejandro Aguirre, Philipp G. Haselwarter, Joseph Tassarotti, Lars Birkedal)* — Higher-order probabilistic relational separation logic with asynchronous couplings.
- [**Owl**](https://github.com/secure-foundations/owl) *(Joshua Gancher, Sydney Gibson, Pratap Singh, Samvid Dharanikota, Bryan Parno)* — Compositional information-flow type systems for computational protocol security.
- [**ProofFrog**](https://github.com/ProofFrog/ProofFrog) — Modern pseudocode game-hopping authoring ergonomics and `cryptocode` export inspiration.

### Symbolic Protocol Verification & Cryptographic DSLs

- [**Tamarin Prover**](https://github.com/tamarin-prover/tamarin-prover) *(Simon Meier, Benedikt Schmidt, Cas Cremers, David Basin, et al.)* — Multiset rewriting, equational theories, and backward-search trace verification.
- [**ProVerif**](https://bblanche.gitlabpages.inria.fr/proverif/) *(Bruno Blanchet, Vincent Cheval, Véronique Cortier, et al.)* — Applied pi-calculus, Horn clause resolution, and observational equivalence for unbounded sessions.
- [**CryptoVerif**](https://bblanche.gitlabpages.inria.fr/CryptoVerif/) *(Bruno Blanchet)* — Automated computational-model protocol verification via game transformations.
- [**Cryptol**](https://github.com/GaloisInc/cryptol) *(Galois, Inc.)* — Executable domain-specific language for bit-precise cryptographic specifications.

### Lattice, Algebraic, Symmetric & ZK Cryptanalysis

- [**`lattice-estimator`**](https://github.com/malb/lattice-estimator) *(Martin R. Albrecht, Rachel Player, Sam Scott, et al.)* — Concrete hardness estimation for LWE, NTRU, and SIS parameters.
- [**`CryptographicEstimators`**](https://github.com/Crypto-TII/CryptographicEstimators) *(Technology Innovation Institute — Emanuele Bellini, Andre Esser, et al.)* — Unified complexity estimators for syndrome decoding, MQ, PKP, and lattice problems.
- [**`flatter`**](https://github.com/keeganryan/flatter) *(Keegan Ryan, Nadia Heninger)* — Fast lattice basis reduction via recursive precision-adaptive QR/LLL.
- [**`fplll`**](https://github.com/fplll/fplll) *(The FPLLL Development Team)* — Floating-point LLL, BKZ, and SVP enumeration algorithms.
- [**`cuso`**](https://github.com/keeganryan/cuso) *(Keegan Ryan, Nadia Heninger)* — Automated Coppersmith small-root solver methodology.
- [**CLAASP**](https://github.com/Crypto-TII/claasp) *(Technology Innovation Institute)* — Automated symmetric-key cryptanalysis (differential, linear, impossible differential, SAT/MILP modeling).
- [**Picus**](https://github.com/Veridise/Picus) & [**`zkbugs`**](https://github.com/zksecurity/zkbugs) *(Veridise / Trail of Bits / 0xPARC community)* — Automated under-constrained ZK circuit determinism checking and curated ZK vulnerability benchmarks.
- [**MiniSat**](http://minisat.se/) · [**CaDiCaL**](https://github.com/arminbiere/cadical) · **LRAT** *(Niklas Eén, Niklas Sörensson, Armin Biere, Marijn Heule, et al.)* — CDCL SAT solving and linearly verifiable UNSAT proof certificates (LRAT).

---

## 3. Optional Pantry Pack Integrations (Tier 2 IPC)

Tier 2 integrations are **optional, user-installed external binaries** ("Pantry Packs") communicated with **strictly over subprocess pipes / file IPC** (`stdin`/`stdout`, JSON, SMT-LIB2, DIMACS, `.tex`). None of these tools are linked into ProofOven binaries, preserving license isolation — especially for copyleft solvers such as `msolve`.

| Tool | Role | Integration Boundary | Upstream License |
| :--- | :--- | :--- | :--- |
| [**Aeneas**](https://github.com/AeneasVerif/aeneas) & [**Charon**](https://github.com/AeneasVerif/charon) | Rust-to-Lean 4 functional translation for verifying real Rust crypto code | External CLI / IPC | `Apache-2.0` |
| [**`hax`**](https://github.com/cryspen/hax) | Rust-to-Lean / F\* / Coq extraction toolchain (Cryspen) | External CLI / IPC | `MIT OR Apache-2.0` |
| [**Z3**](https://github.com/Z3Prover/z3) | SMT solver for bitvectors, arrays, and arithmetic proof obligations | SMT-LIB2 subprocess IPC | `MIT` |
| [**cvc5**](https://github.com/cvc5/cvc5) | SMT solver with strong finite-field (`QF_FF`) and quantifier support | SMT-LIB2 subprocess IPC | `BSD-3-Clause` |
| [**Bitwuzla**](https://github.com/bitwuzla/bitwuzla) | High-performance bitvector & array SMT solver | SMT-LIB2 subprocess IPC | `MIT` |
| [**G6K**](https://github.com/fplll/g6k) | General Sieve Kernel for concrete lattice sieving experiments | Subprocess / file IPC | `Apache-2.0` |
| [**`msolve`**](https://github.com/algebraic-solving/msolve) | Multivariate polynomial system / Gröbner basis solver over $\mathbb{F}_p$ and $\mathbb{Q}$ | **Strict subprocess IPC only** (never linked) | **`GPL-2.0-or-later`** |
| [**Tectonic**](https://github.com/tectonic-typesetting/tectonic) & [**`cryptocode`**](https://ctan.org/pkg/cryptocode) | Self-contained LaTeX compilation and cryptographic game/protocol typesetting | Subprocess `.tex` → `.pdf` IPC | `MIT` · `LPPL-1.3c` |

---

## 4. Optional BYOL Commercial / Hardware Interop (Tier 3)

Tier 3 integrations require **no proprietary SDK or runtime to be distributed with ProofOven**. Users who hold their own licenses or hardware toolkits may opt in via standard interchange formats or optional external adapters:

| System | Role | Interop Mechanism | Licensing Model |
| :--- | :--- | :--- | :--- |
| [**Gurobi Optimizer**](https://www.gurobi.com/) | Commercial MILP solver for large-scale symmetric trail / S-box cryptanalysis | Standard `.mps` / `.lp` model export & `.sol` import (no Gurobi libraries bundled) | Commercial (Bring Your Own License) |
| [**NVIDIA CUDA**](https://developer.nvidia.com/cuda-toolkit) · [**Ingonyama ICICLE**](https://github.com/ingonyama-zk/icicle) | Optional GPU acceleration for NTT, MSM, and batch lattice/field workloads | Optional user-installed runtime / external worker IPC (CPU & WebGPU remain default) | Proprietary CUDA EULA / Commercial & MIT-variant ICICLE |

---

## 5. Documentation Site Stack

This documentation website is built from the Markdown sources in `docs/` using:

- [**TanStack Start**](https://tanstack.com/start), [**TanStack Router**](https://tanstack.com/router), and [**TanStack Table**](https://tanstack.com/table) — Static prerendering, type-safe routing, and interactive Security Matrix / Diagnostics tables.
- [**Shiki**](https://shiki.style/) — Build-time syntax highlighting powered directly by ProofOven's VS Code TextMate grammars (`.oven` and `.kitchen`).
- [**unified**](https://unifiedjs.com/) / [**remark**](https://github.com/remarkjs/remark) / [**KaTeX**](https://katex.org/) — Markdown parsing and cryptographic math rendering.
- [**MiniSearch**](https://github.com/lucaong/minisearch) — Fast client-side fuzzy full-text search (`⌘K`).
- [**Tailwind CSS**](https://tailwindcss.com/) & [**Bun**](https://bun.sh/) — Styling and build toolchain, visually inspired by the clarity of [**Pinia**](https://pinia.vuejs.org/) / [**VitePress**](https://vitepress.dev/).
