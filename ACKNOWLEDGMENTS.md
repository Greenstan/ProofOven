# Acknowledgments & Attribution

ProofOven is released under the [MIT License](LICENSE) and built on a **strictly permissive core** backed by a Lean 4 certifying kernel. This document records our four-tier dependency and attribution boundary:

- **Tier 1 (Bundled Permissive Libraries & Submodules):** Permissively licensed crates, Lean libraries, and UI frameworks linked directly into ProofOven (or planned for direct integration).
- **Tier 0 (Clean-Room Implementations Inspired by Research & Open-Source Systems):** Published cryptographic verification frameworks, symbolic protocol provers, and cryptanalysis engines whose papers, algorithms, and semantics inspired ProofOven's clean-room Rust and Lean 4 implementations.
- **Tier 2 (Optional Pantry Pack Integrations — Strict IPC):** External solvers and toolchains invoked exclusively as separate subprocesses over structured IPC (never statically or dynamically linked).
- **Tier 3 (Optional BYOL Commercial / Hardware Interop):** Bring-your-own-license commercial solvers and vendor GPU SDKs interfaced via standard file formats or optional user-supplied runtime adapters.

For the exact machine-extracted inventory of every crate currently resolved in `compiler/Cargo.lock`, see [`THIRD_PARTY_NOTICES/LICENSES.md`](THIRD_PARTY_NOTICES/LICENSES.md).

---

## Section A — Bundled Permissive Libraries & Submodules (Tier 1)

All Tier 1 dependencies are governed by strictly permissive SPDX licenses (enforced in CI via [`compiler/deny.toml`](compiler/deny.toml)).

### Equality Saturation, Incremental Compilation, JIT & Compute

| Project | Role in ProofOven | Status | SPDX License | Upstream URL |
| :--- | :--- | :--- | :--- | :--- |
| **`egg`** / **`egglog`** | E-graph equality saturation for algebraic/cryptographic rewriting (`proofoven-rewrite`) | Linked (`egg 0.9.5`) / Planned (`egglog`) | `MIT` | https://github.com/egraphs-good/egg · https://github.com/egraphs-good/egglog |
| **`salsa`** | Incremental, demand-driven query engine for IDE/LSP & compiler passes | Planned | `Apache-2.0 OR MIT` | https://github.com/salsa-rs/salsa |
| **`cranelift`** | Optional native JIT backend for high-throughput protocol/oracle simulation | Optional / Planned | `Apache-2.0 WITH LLVM-exception` | https://github.com/bytecodealliance/wasmtime/tree/main/cranelift |
| **`wgpu`** | Cross-platform WebGPU compute backend for parallel cryptanalysis workloads | Planned | `MIT OR Apache-2.0` | https://github.com/gfx-rs/wgpu |

### Cryptography, Finite Fields & Post-Quantum Primitives

| Project | Role in ProofOven | Status | SPDX License | Upstream URL |
| :--- | :--- | :--- | :--- | :--- |
| **`arkworks`** | Finite fields, elliptic curves, pairings, and R1CS/SNARK algebra | Planned | `MIT OR Apache-2.0` | https://github.com/arkworks-rs |
| **`curve25519-dalek`** | Constant-time Curve25519 / Ristretto255 group arithmetic | Planned | `BSD-3-Clause` | https://github.com/dalek-cryptography/curve25519-dalek |
| **RustCrypto** (`aes`, `sha2`, `p256`) | Block ciphers, hash functions, and NIST P-256 primitives | Linked (`aes 0.8.4`, `sha2 0.10.9`) / Planned (`p256`) | `MIT OR Apache-2.0` | https://github.com/RustCrypto |
| **`blake3`** | Fast cryptographic hashing for content-addressed IR and proof artifacts | Linked (`1.8.9`) | `CC0-1.0 OR Apache-2.0 OR Apache-2.0 WITH LLVM-exception` | https://github.com/BLAKE3-team/BLAKE3 |
| **`libcrux`** / **`ml-kem`** | Formally verified post-quantum ML-KEM / ML-DSA reference implementations | Planned | `Apache-2.0 OR MIT` | https://github.com/cryspen/libcrux · https://github.com/RustCrypto/KEMs |

### Embedded Permissive Solvers (SAT & MILP)

| Project | Role in ProofOven | Status | SPDX License | Upstream URL |
| :--- | :--- | :--- | :--- | :--- |
| **CaDiCaL** / **`rustsat`** | Permissive CDCL SAT solver & Rust SAT encoding/LRAT proof interface | Planned | `MIT` | https://github.com/arminbiere/cadical · https://github.com/chrjabs/rustsat |
| **HiGHS** | High-performance linear & mixed-integer programming (MILP) solver for differential/linear trail search | Planned | `MIT` | https://github.com/ERGO-Code/HiGHS |

### Lean 4 Certifying Core & Mathematical Libraries

| Project | Role in ProofOven | Status | SPDX License | Upstream URL |
| :--- | :--- | :--- | :--- | :--- |
| **Lean 4** | Trusted proof-checking kernel (`lean/ProofOven/Kernel`, `v4.16.0`) | Active (`lean/`) | `Apache-2.0` | https://github.com/leanprover/lean4 |
| **Mathlib4** | Formalized algebra, probability, and finite-field foundations | Planned | `Apache-2.0` | https://github.com/leanprover-community/mathlib4 |
| **VCVio** | Verified Cryptographic Verification in Lean 4 (oracle computations & game-hopping) | Planned | `Apache-2.0` | https://github.com/dtumad/VCV-io |
| **SampCert** | Formally verified discrete Gaussian & differential-privacy samplers in Lean 4 | Planned | `Apache-2.0` | https://github.com/leanprover/SampCert |
| **CompPoly** | Computable multivariate polynomials for Lean 4 cryptographic proofs | Planned | `Apache-2.0` | https://github.com/Verified-zkEVM/CompPoly |
| **ArkLib** | Formally verified IOP / SNARK / FRI proof frameworks in Lean 4 | Planned | `Apache-2.0` | https://github.com/Verified-zkEVM/ArkLib |

### Parallelism, CLI, Diagnostics, LSP & Visual Studio UI

| Project | Role in ProofOven | Status | SPDX License | Upstream URL |
| :--- | :--- | :--- | :--- | :--- |
| **`rayon`** | Work-stealing data parallelism for simulation & cryptanalysis | Linked (`1.12.0`) | `MIT OR Apache-2.0` | https://github.com/rayon-rs/rayon |
| **`pulp`** | Portable explicit SIMD dispatch for algebraic & lattice kernels | Planned | `MIT` | https://github.com/sarah-quinones/pulp |
| **`rtrb`** | Lock-free single-producer/single-consumer ring buffer for streaming telemetry | Planned | `MIT OR Apache-2.0` | https://github.com/mgeier/rtrb |
| **`clap`** / **`clap_complete`** | Command-line argument parsing and shell completions (`oven` CLI) | Linked (`4.6.10` / `4.6.12`) | `MIT OR Apache-2.0` | https://github.com/clap-rs/clap |
| **`ratatui`** / **`crossterm`** | Interactive terminal UI dashboard (`oven` TUI) | Linked (`0.29.0` / `0.29.0`) | `MIT` | https://github.com/ratatui/ratatui · https://github.com/crossterm-rs/crossterm |
| **`miette`** / **`ariadne`** | Rich span-annotated compiler and proof diagnostics | Planned | `Apache-2.0` (`miette`) · `MIT` (`ariadne`) | https://github.com/zkat/miette · https://github.com/zesterer/ariadne |
| **`tower-lsp`** | Language Server Protocol server for editor integrations | Planned | `MIT OR Apache-2.0` | https://github.com/ebkalderon/tower-lsp |
| **Tauri 2** | Native desktop shell for the ProofOven Visual Studio workbench | Planned | `MIT OR Apache-2.0` | https://github.com/tauri-apps/tauri |

---

## Section B — Clean-Room Implementations Inspired by Research & Open-Source Systems (Tier 0)

ProofOven's Rust compiler, proof assistant, and cryptanalysis engines are **clean-room implementations** written from scratch in Rust and Lean 4. They do **not** copy or link source code from any GPL, LGPL, or AGPL codebase. We gratefully acknowledge the pioneering research systems, formalisms, and published algorithms that inspired ProofOven's design:

### Computational Security Proofs & Game-Hopping Logics

- **EasyCrypt** (Gilles Barthe, Benjamin Grégoire, Pierre-Yves Strub, François Dupressoir, et al.) — Relational Hoare Logic (pRHL), module-based game-hopping, and concrete security reductions. https://github.com/EasyCrypt/easycrypt
- **CertiCrypt** (Gilles Barthe, Benjamin Grégoire, Santiago Zanella Béguelin) — Foundational framework for machine-checked cryptographic proofs in Coq. https://certicrypt.gforge.inria.fr/
- **SSProve** (Philipp G. Haselwarter, Exequiel Rivas, Antoine Van Muylder, Théo Winterhalter, Carmine Abate, Nikolaj Sidorenco, Cătălin Hriţcu, Kenji Maillard, Bas Spitters) — Modular state-separating proofs and package algebra. https://github.com/SSProve/ssprove
- **IPDL** (Gilles Barthe, Xiong Fan, Joshua Gancher, Benjamin Grégoire, Charlie Jacomme, Elaine Shi) — Interactive Probabilistic Dependency Logic for equational UC-style protocol proofs. https://github.com/jgancher/ipdl
- **CryptHOL** (Andreas Lochbihler, S. Reza Sefidgar, David Basin, Ueli Maurer) — Shallowly embedded probabilistic relational reasoning and constructive cryptography. https://www.isa-afp.org/entries/CryptHOL.html
- **Clutch** (Simon Oddershede Gregersen, Alejandro Aguirre, Philipp G. Haselwarter, Joseph Tassarotti, Lars Birkedal) — Higher-order probabilistic relational separation logic with asynchronous couplings. https://github.com/logsem/clutch
- **Owl** (Joshua Gancher, Sydney Gibson, Pratap Singh, Samvid Dharanikota, Bryan Parno) — Compositional information-flow type systems for computational protocol security. https://github.com/owl-lang/owl

### Symbolic Protocol Verification & Cryptographic DSLs

- **Tamarin Prover** (Simon Meier, Benedikt Schmidt, Cas Cremers, David Basin, et al.) — Multiset rewriting, equational theories, and backward-search trace verification. https://github.com/tamarin-prover/tamarin-prover
- **ProVerif** (Bruno Blanchet, Vincent Cheval, Véronique Cortier, et al.) — Applied pi-calculus, Horn clause resolution, and observational equivalence for unbounded sessions. https://bblanche.gitlabpages.inria.fr/proverif/
- **Cryptol** (Galois, Inc.) — Executable domain-specific language for bit-precise cryptographic specifications. https://github.com/GaloisInc/cryptol

### Lattice, Algebraic, Symmetric & ZK Cryptanalysis

- **`lattice-estimator`** (Martin R. Albrecht, Rachel Player, Sam Scott, et al.) — Concrete hardness estimation for LWE, NTRU, and SIS parameters. https://github.com/malb/lattice-estimator
- **`CryptographicEstimators`** (Technology Innovation Institute — Emanuele Bellini, Andre Esser, et al.) — Unified complexity estimators for syndrome decoding, MQ, PKP, and lattice problems. https://github.com/Crypto-TII/CryptographicEstimators
- **`flatter`** (Keegan Ryan, Nadia Heninger) — Fast lattice basis reduction via recursive precision-adaptive QR/LLL. https://github.com/keeganryan/flatter
- **`fplll`** (The FPLLL Development Team) — Floating-point LLL, BKZ, and SVP enumeration algorithms. https://github.com/fplll/fplll
- **`cuso`** (Keegan Ryan, Nadia Heninger) — Automated Coppersmith small-root solver methodology. https://github.com/keeganryan/cuso
- **CLAASP** (Technology Innovation Institute) — Automated symmetric-key cryptanalysis (differential, linear, impossible differential, SAT/MILP modeling). https://github.com/Crypto-TII/claasp
- **Picus** & **`zkbugs`** (Veridise / Trail of Bits / 0xPARC community) — Automated under-constrained ZK circuit determinism checking and curated ZK vulnerability benchmarks. https://github.com/Veridise/Picus · https://github.com/0xPARC/zk-bug-tracker
- **MiniSat** / **CaDiCaL** / **LRAT** (Niklas Eén, Niklas Sörensson, Armin Biere, Marijn Heule, et al.) — CDCL SAT solving and linearly verifiable UNSAT proof certificates (LRAT). http://minisat.se/ · https://github.com/arminbiere/cadical

---

## Section C — Optional Pantry Pack Integrations (Tier 2 IPC)

Tier 2 integrations are **optional, user-installed external binaries** ("Pantry Packs") communicated with **strictly over subprocess pipes / file IPC** (`stdin`/`stdout`, JSON, SMT-LIB2, DIMACS, `.tex`). None of these tools are linked into ProofOven binaries, preserving license isolation — especially for copyleft solvers such as `msolve`.

| Tool | Role | Integration Boundary | Upstream License | Upstream URL |
| :--- | :--- | :--- | :--- | :--- |
| **Aeneas** & **Charon** | Rust-to-Lean 4 functional translation for verifying real Rust crypto code | External CLI / IPC | `Apache-2.0` | https://github.com/AeneasVerif/aeneas · https://github.com/AeneasVerif/charon |
| **`hax`** | Rust-to-Lean / F* / Coq extraction toolchain (Cryspen) | External CLI / IPC | `MIT OR Apache-2.0` | https://github.com/hacspec/hax |
| **Z3** | SMT solver for bitvectors, arrays, and arithmetic proof obligations | SMT-LIB2 subprocess IPC | `MIT` | https://github.com/Z3Prover/z3 |
| **cvc5** | SMT solver with strong finite-field (`QF_FF`) and quantifier support | SMT-LIB2 subprocess IPC | `BSD-3-Clause` | https://github.com/cvc5/cvc5 |
| **Bitwuzla** | High-performance bitvector & array SMT solver | SMT-LIB2 subprocess IPC | `MIT` | https://github.com/bitwuzla/bitwuzla |
| **G6K** | General Sieve Kernel for concrete lattice sieving experiments | Subprocess / file IPC | `Apache-2.0` | https://github.com/fplll/g6k |
| **`msolve`** | Multivariate polynomial system / Gröbner basis solver over $\mathbb{F}_p$ and $\mathbb{Q}$ | **Strict subprocess IPC only** (never linked) | **`GPL-2.0-or-later`** | https://github.com/algebraic-solving/msolve |
| **Tectonic** & **`cryptocode`** | Self-contained LaTeX compilation and cryptographic game/protocol typesetting | Subprocess `.tex` → `.pdf` IPC | `MIT` (`tectonic`) · `LPPL-1.3c` (`cryptocode`) | https://github.com/tectonic-typesetting/tectonic · https://ctan.org/pkg/cryptocode |

---

## Section D — Optional BYOL Commercial / Hardware Interop (Tier 3)

Tier 3 integrations require **no proprietary SDK or runtime to be distributed with ProofOven**. Users who hold their own licenses or hardware toolkits may opt in via standard interchange formats or optional external adapters:

| System | Role | Interop Mechanism | Licensing Model | Upstream URL |
| :--- | :--- | :--- | :--- | :--- |
| **Gurobi Optimizer** | Commercial MILP solver for large-scale symmetric trail / S-box cryptanalysis | Standard `.mps` / `.lp` model export & `.sol` import (no Gurobi libraries bundled) | Commercial (Bring Your Own License) | https://www.gurobi.com/ |
| **NVIDIA CUDA** / **Ingonyama ICICLE** | Optional GPU acceleration for NTT, MSM, and batch lattice/field workloads | Optional user-installed runtime / external worker IPC (CPU & WebGPU remain default) | Proprietary CUDA EULA / Commercial & MIT-variant ICICLE | https://developer.nvidia.com/cuda-toolkit · https://github.com/ingonyama-zk/icicle |
