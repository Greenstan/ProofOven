# ProofOven — Master Specification & Architectural Blueprint

> **ProofOven** is an all-inclusive, high-performance cryptographic language, simulator, proof-of-security checker, cryptanalysis engine, and visual workbench—designed to become the primary environment in which cryptographers design, run, analyze, prove, break, and publish modern cryptographic protocols and primitives.

---

## 1. Executive Vision & Core Pillars

ProofOven bridges the gap between **specification DSLs** (like Cryptol), **computer-aided security provers** (like EasyCrypt, SSProve, IPDL, CryptHOL, VCVio, qrhl-tool), **symmetric & algebraic cryptanalysis suites** (like CLAASP, CASCADA, flatter/fplll, msolve, lattice-estimator), **protocol simulators & LaTeX publishers**, and **high-performance native implementations** (Rust + Aeneas).

1. **Express Anything in One Prover-Style Language (`.oven`):**
   - Covers the full span of *Introduction to Modern Cryptography* (Katz & Lindell, 3rd ed.), *A Graduate Course in Applied Cryptography* (Boneh & Shoup, v0.6), and modern frontiers: **PQC** (LWE/RLWE/MLWE/SIS/NTRU/code-based/isogenies/hash-based), **Quantum Cryptography** (QROM, O2H, BB84/QKD, linear no-cloning quantum registers), **Indistinguishability Obfuscation (iO)**, **ZKP / SNARKs / SNARGs / Bulletproofs / IOPs / Σ-protocols**, **Time-Lock Puzzles & VDFs**, **MPC / 2PC / PSI / FHE / ABE / FE**, and **Privacy-Preserving ML (PPML)**.
   - Open-world extensible: new algebraic structures, oracle models, hardness assumptions, and primitives are written in `.oven` user space without forking the compiler—with first-class arrow closures (`=>`), `print`/`log`/`assert` party-view inspection, clean concrete-vs-`stub` (`using`) swapping, high-level `zk_tx` contract-style ZKP proofs, algorithmic input generators, and in-code `bench` (`time`/`bigo`) blocks.
2. **Circuit-Builder Standard Library & Typed Hardness Assumptions:**
   - Users can build primitives from scratch or compose built-in subcomponents (S-boxes, ARX, sponges, RO/QROM, PRFs, commitments, AHE/FHE, Bulletproofs), protocols, and first-class typed **hardness assumptions** (`DDH`, `RSA`, `LWE`/`MLWE`, `SIS`, `RSW`, `iO`, etc.).
   - Every native primitive obeys the **4-Representation Contract**: (a) fast executable Rust, (b) SAT/MILP/SMT cryptanalysis encodings (DDT/LAT/BCT), (c) sound E-graph rewrite rules, and (d) Lean 4 formal security interfaces.
3. **Multi-Party Computer Simulation, Subcomponent Time-Stepping & Zero-Drift LaTeX Export:**
   - Define $N$-party multi-round/reactive protocols with arbitrary combinations of corruption models (**Honest, Semi-Honest, Malicious, Covert, Fail-Stop; Static & Adaptive**).
   - Run seeded deterministic debug sessions or parallel Rayon Monte Carlo/parameter sweeps to inspect every party's full **view** (inputs, outputs, messages, nonces, random coins, RO transcripts, internal state) and step time-by-time through nested subcomponents (e.g., individual S-boxes or ZKP sub-rounds).
   - Compile directly from the verified source of truth to publication-ready LaTeX (`cryptocode`, `algorithm2e`, TikZ sequence/dataflow diagrams, and bound tables).
4. **Flagship Advantage — Automated Security Proof Checker, Scenario Tree & Concrete Complexity Engine:**
   - Given a construction $\Pi$, ideal functionality $\mathcal{F}$ (or security goal), assumptions, and threat model, ProofOven generates a **Scenario Matrix & Proof Obligation DAG** covering **Game-Based (IND/UF)**, **Reactive Simulation (Real-vs-Ideal / UC / Constructive Crypto)**, **Information-Theoretic (Perfect $\varepsilon=0$ / Statistical TVD)**, and **Quantum (QROM / qRHL / O2H)** proofs.
   - **Model Adequacy Checker (Anti-Shortcut Gate):** Blocks weak single-round games on stateful multi-round protocols (such as reactive PSI-CA / PSI-SUM), enforces exact protocol-to-experiment IR sharing, and enforces primitive strength contracts (e.g., `KnowledgeSoundness`/`Extract` vs. plain `Soundness`).
   - **Deterministic, LLM-Free Proof Search + Lean 4 Certifying Core:** Combines `egg`/`egglog` E-graph equality saturation, CryptoVerif-style pattern-directed assumption matching, $\delta$-round hybrid lifting, and CEGIS simulator synthesis—with **Lean 4 + Mathlib** (plus bidirectional `VCVio` interop) as the tiny trusted kernel. Planned later track: an independent pure-Rust certificate checker (`proofoven-certcheck`, default for zero-Lean/WASM runs) with optional `--certify-lean` + CI differential parity, future Aeneas verification against `HopProof.lean`, and structured hop evidence closing the current label-only hop gap (see [`04-security-prover-and-complexity/lean-kernel-plan.md`](04-security-prover-and-complexity/lean-kernel-plan.md) §8).
   - **Concrete Complexity, Break-Cost & Big-$O$ Analyzer:** For non-IT protocols, parses the Lean-certified reduction and connects to pinned cryptanalytic estimators (`lattice-estimator`, `CryptographicEstimators`, GNFS, Pollard-$\rho$/Cheon, Grover/BHT/Shor) to output **classical & quantum bit-security**, required parameter sizes, tightness gaps, and the **bottleneck assumption**—paired with **`oven bigo`**, a static + empirical multi-axis **Big-$O$ / $\Theta$** algorithm complexity analyzer (compute time, sequential depth, communication bits, rounds, queries, qubits) exporting zero-drift LaTeX tables.
5. **Integrated, Open-World Extensible Cryptanalysis & Falsification Engine:**
   - **Key/Value/Algebraic attacks:** CRT/Håstad (incl. affine linear-padded), Coppersmith (`cuso`), Wiener/Boneh–Durfee, CFRAC/SQUFOF/ECM/Pollard-$\rho$ and common-modulus RSA, Pohlig–Hellman/BSGS/Pollard-$\rho$ (plus memoryless rho), LLL/BKZ/sieving (`flatter` + `fplll` + opt. `G6K`) for ECDSA HNP & lattices, Gröbner/CICO FreeLunch (`msolve`) for arithmetization-oriented hashes. Late-horizon planned tracks (post-Phase-5/deferred; no new syntax): generic multivariate Coppersmith engine for full partial-key-exposure families, bounded protocol symbolic checker, generic SPN/Feistel/ARX/Sponge cipher front-end, and pure-Rust SIQS with GNFS kept as an explicit unmodeled/external boundary.
   - **Automated Symmetric Cryptanalysis:** Compiles Bit/Word IR to MILP (`HiGHS`/Gurobi), SAT (`CaDiCaL`/`Kissat`), SMT (`Bitwuzla`/`Z3`), and CP for differential, linear, boomerang, impossible-differential, RX/ARX, division-property, and outer key-recovery (`Autoguess`/`Zero`) trails—with Lean 4 LRAT-verified `MinTrailActiveSBoxes` bounds and strict **Epistemic Horizon Receipts**.
   - **Protocol & ZK Falsification + User-Defined Attacks:** Bounded SMT + Horn/MSR trace search for replay, reflection, Frozen Heart, malleability, missing `zkpVfy`, concurrent ROS linearity, `Picus`-style under-constrained ZK circuits (`cvc5` `QF_FF`), and finite-domain reduction counterexamples—all open-world extensible via user `.oven` `detector`/`attack_model` blocks and `AttackStrategy` plugins without forking the compiler.
6. **High-Performance Rust Engine, Rich `oven` CLI/TUI & Visual Studio GUI:**
   - Built as a modular 10-crate Rust workspace (`salsa` incremental queries, `rayon` + `pulp` SIMD sweeps, lock-free `rtrb` trace streaming, supervised IPC for external solvers & license-isolated tools, optional Rust codegen + `Aeneas` verification).
   - **Rich `oven` (`proofoven`) CLI & `ratatui` TUI Workbench (Day-1 Daily Driver):** TrueColor cards, annotated `miette`/`ariadne` diagnostics, live multi-stage progress, Unicode Game-Hop DAGs, Braille bit-security curves, and terminal active S-box heatmaps—centered on **`oven bake`** (proves security: **`✓ BAKED`** / **`◐ PAR-BAKED`** vs. **`◔ UNDERBAKED`** / **`⚠ BURNT (WEAK)`** / **`🔥 BURNT`** with exact failing game-hop autopsy, assumption-mismatch diagnosis, re-executed attack witness, and repair recipe), **`oven cook`** (produces ready-to-use deliverables: `--to latex` visual protocols, `--to bin` standalone native CLI executables, `--to lean`, and `--to rust --verify-aeneas`), and **`oven roast` / `eval` / `repl` / `bench` / `bigo`**.
   - **Tauri 2 Desktop Studio** (Phase 4, plus optional VS Code LSP) providing a 2-way synced circuit/protocol node composer, time-travel subcomponent trace debugger, interactive proof-tree & game-hop diff viewer, live bit-security curve plotter, active S-box heatmap, and live LaTeX preview.

---

## 2. Researcher Workflow: Progressive Formalization (L0 → L3)

Real cryptographers iterate top-down on whiteboards, throwaway scripts, and Overleaf before formalizing. To match that natural workflow without sacrificing soundness, ProofOven uses **four progressive formalization levels** (detailed in [`ROADMAP.md`](ROADMAP.md)):

- **L0 (Whiteboard Sketch):** Rough multi-party pseudocode + opaque `sketch_op` boxes + asymptotic `negl(λ)` → immediate mock execution, per-party views, and Overleaf-ready draft LaTeX (`\input{oven_gen/...}`, marked `\PODraft`).
- **L1 (Runnable & Sanity-Checked):** Concrete algebra + corruption model + ideal functionality $\mathcal{F}$ → Rayon parameter sweeps, subcomponent tracing, and warning-mode Adequacy + bounded SMT falsification.
- **L2 (Proof Outline):** Top-down hybrid sequence `Real (H₀) ~ H₁ ~ ... ~ Ideal` allowing `admit_hop` on routine steps → validates global reduction structure, catches broken reductions & dropped terms in seconds, and emits **crypto-native repair diagnostics** (e.g., *"Upgrade `Ψ_L` from `Soundness` to `KnowledgeSoundness` so `Sim_L` can extract `β`"*).
- **L3 (Fully Certified):** Zero `admit_hop`, Lean 4 kernel-verified certificate, asymptotic-to-concrete bound refinement (`t, q, ε`), bit-security curves, and camera-ready verified LaTeX.

---

## 3. High-Level System Architecture

```mermaid
flowchart TB
    subgraph UI["User Surfaces"]
        DSL["Rich oven CLI & ratatui TUI\n(compile, roast, bake, cook, trace, attack)"]
        GUI["ProofOven Visual Studio\n(Tauri 2 + React Flow + Timeline)"]
    end

    subgraph FRONT["Compiler Frontend (Rust — Salsa Incremental)"]
        PARSE["Lexer / CST Parser / Type & Effect Checker\n(Dependent-Lite, Linear Quantum, Graded Cost)"]
        IR["Unified Stratified Typed IR\n• BitWordIR  (S-boxes, ARX, GF(2^n))\n• AlgLatQIR  (Fields, Groups, Lattices, Qubits)\n• ProtoIR    (Reactive Parties, F, Channels, Corruptions)"]
        STDLIB["Batteries-Included Stdlib\n(4-Rep Primitives, Protocols, 34+ Assumptions)"]
    end

    subgraph ENGINES["Core Deterministic Rust Engines"]
        EXEC["Execution & View Engine\n(Rayon Sweeps, Multi-Party Views,\nTime-Travel Subcomponent Tracer)"]
        LATEX["LaTeX Exporter\n(cryptocode, algorithm2e, TikZ,\nVerified Bound Tables)"]
        PROVER["Security Prover & Adequacy Gate\n(Scenario Matrix, E-Graph/egg,\nCEGIS Sim Synthesis, Hybrid Lifting)"]
        COMPLEX["Complexity & Break-Cost Engine\n(Tightness Audit, Lattice Estimator,\nGNFS, Pollard-rho, Grover/Shor)"]
        CRYPT["Cryptanalysis & Falsifier\n(CRT/Coppersmith, flatter/fplll, msolve,\nMILP/SAT/SMT Trails, BMC/Horn)"]
    end

    subgraph CERT["Certifying Kernel & Code Verification"]
        LEAN["Lean 4 + Mathlib Certifying Core\n(Reactive Packages, IT/Stat/Comp Bounds,\nLRAT Checker, QROM/O2H, VCVio Bridge)"]
        AENEAS["Optional Rust Codegen → Charon → Aeneas → Lean 4"]
    end

    DSL <-->|"2-Way CST Sync"| GUI
    DSL --> PARSE
    GUI --> PARSE
    STDLIB --> PARSE
    PARSE --> IR

    IR --> EXEC
    IR --> LATEX
    IR --> PROVER
    IR --> CRYPT
    IR --> AENEAS

    EXEC -->|"Trace Streams (Arrow/rtrb)"| GUI
    LATEX -->|"Live Preview"| GUI
    PROVER -->|"Certificates"| LEAN
    CRYPT -->|"LRAT / Witness Certs"| LEAN
    LEAN -->|"Verified Bound AST"| COMPLEX
    COMPLEX -->|"Bit-Security Curves"| GUI
    PROVER -->|"Proof DAG / Diffs"| GUI
    CRYPT -->|"Attack Traces / Heatmaps"| GUI
```

---

## 4. Module Specification Directory

Each module has its own detailed engineering specification under `specs/`:

| # | Module | Specification Files | Core Scope |
| :--- | :--- | :--- | :--- |
| **01** | **Language & Unified Typed IR** | [`01-language-and-ir/plan.md`](01-language-and-ir/plan.md)<br>[`01-language-and-ir/grammar-and-proof-dsl.md`](01-language-and-ir/grammar-and-proof-dsl.md)<br>[`01-language-and-ir/textbook-and-research-coverage.md`](01-language-and-ir/textbook-and-research-coverage.md) | `.oven` full unambiguous EBNF grammar, L0–L3 proof/scenario/hint DSL, diagnostic code registry, dependent-lite + linear quantum + graded cost/effect type system, 3-layer Rust IR, open-world extensibility, full Katz–Lindell & Boneh–Shoup + modern frontier coverage |
| **02** | **Stdlib, Primitives & Assumptions** | [`02-stdlib-primitives-and-assumptions/plan.md`](02-stdlib-primitives-and-assumptions/plan.md)<br>[`02-stdlib-primitives-and-assumptions/catalog.md`](02-stdlib-primitives-and-assumptions/catalog.md) | Circuit-builder component architecture, 4-representation primitive contract, 34+ typed hardness assumptions & implication graph, `SecSemVer` package registry, full primitive/protocol catalog |
| **03** | **Multi-Party Execution, Simulation & LaTeX** | [`03-execution-simulation-and-latex/plan.md`](03-execution-simulation-and-latex/plan.md) | $N$-party mixed corruption models, deterministic & Rayon parallel sweeps, full `PartyView` + RO/QROM transcripts, time-travel subcomponent trace debugger, zero-drift `cryptocode`/TikZ LaTeX compiler |
| **04** | **Security Prover, Proof Graph & Complexity** | [`04-security-prover-and-complexity/plan.md`](04-security-prover-and-complexity/plan.md)<br>[`04-security-prover-and-complexity/lean-kernel-plan.md`](04-security-prover-and-complexity/lean-kernel-plan.md) | Scenario matrix & proof DAG, Model Adequacy Gate, deterministic 4-stratum `egg` E-graph + pattern matching + `ReductionFalsifier` + CEGIS simulator search, sliced Lean 4 reactive core + `ProofCertificateV1` wire protocol + `VCVio` bridge + QROM/O2H, classical/quantum break-cost & bit-security engine |
| **05** | **Cryptanalysis & Attack Engine** | [`05-cryptanalysis-engine/plan.md`](05-cryptanalysis-engine/plan.md) | CRT/Håstad, Coppersmith, Wiener/Boneh–Durfee, DLOG, `flatter`/`fplll` lattices (HNP/LWE), `msolve` Gröbner bases, MILP/SAT/SMT/CP symmetric trail search + Lean LRAT bounds, BMC + Horn/MSR protocol falsifiers |
| **06** | **Rust Runtime, Rich CLI/TUI & External Tooling** | [`06-rust-runtime-and-integrations/plan.md`](06-rust-runtime-and-integrations/plan.md)<br>[`06-rust-runtime-and-integrations/cli-plan.md`](06-rust-runtime-and-integrations/cli-plan.md)<br>[`06-rust-runtime-and-integrations/web-tooling-report.md`](06-rust-runtime-and-integrations/web-tooling-report.md) | 10-crate Rust workspace, rich `oven` CLI & `ratatui` TUI (`compile`, `roast`, `bake` → `BAKED`/`BURNT` forensics, `cook`, `trace`, `attack`/`burn`, `estimate`, `doctor`), `salsa`/`rayon`/`pulp`/`rtrb` runtime, supervised IPC solver pools, license-tiered `deny.toml` strategy, and 49+ tool web research report |
| **07** | **Visual Studio / GUI Workbench** | [`07-gui-and-visual-studio/plan.md`](07-gui-and-visual-studio/plan.md) | Tauri 2 + React/TS studio: searchable primitive/assumption browser, 2-way synced circuit/protocol node composer, time-stepped S-box & per-party view debugger, proof DAG/diff inspector, complexity plotter, cryptanalysis heatmap & live LaTeX preview |
| **08** | **Verification, Benchmarks & Exotic Test Suite** | [`08-verification-and-test-suite/plan.md`](08-verification-and-test-suite/plan.md)<br>[`08-verification-and-test-suite/benchmark-and-exotic-matrix.md`](08-verification-and-test-suite/benchmark-and-exotic-matrix.md) | Lean 4 language/compiler metatheory & rewrite soundness, 14 zero-false-positive mutation operators (100% kill-rate), NIST/RFC/Wycheproof KATs, 56-case Broken/Weak/Strong crypto suite, 18-workload cross-tool Nix/Docker benchmark harness (vs. 19 tools), and 24 exotic/unorthodox protocol completeness suite |

---

## 5. Cross-Module Interface Contracts

To keep all 8 modules independently buildable and strictly synchronized:

1. **Single Canonical IR (`proofoven-ir`):** Every downstream engine—Execution (`03`), LaTeX (`03`), Adequacy & Prover (`04`), Cryptanalysis (`05`), Lean Bridge (`04`/`06`), and Visual Composer (`07`)—consumes the exact same BLAKE3-hashed `TypedIR` produced by `proofoven-syntax` (`01`). Protocol-to-experiment drift and LaTeX-to-code drift are eliminated by construction.
2. **4-Representation Primitive Bundle (`02` ↔ `03`/`04`/`05`/`06`):** Every stdlib component registers a `PrimitiveBundle` binding executable Rust, solver encodings, E-graph rewrite rules, and Lean 4 interfaces, governed by maturity tiers (`Experimental` → `VerifiedSpec` → `Audited` → `Certified`).
3. **Certified Bound AST (`04` ↔ `03`/`06`/`07`):** The Lean 4 kernel outputs a machine-checked `BoundAST` (either `Unconditional(ε)` for IT proofs or `Computational(Σ c_i · Adv_i(t_i, q_i) + ε_stat)`). Module 04's Complexity Engine turns that exact AST into classical/quantum bit-security curves; Module 03's LaTeX exporter renders it into publication tables; Module 07's GUI plots it live.
4. **Zero-False-Positive Witness Verification (`05` ↔ `03`/`04`):** Any attack synthesized by Module 05 (key recovery, differential trail, replay trace, or broken reduction counterexample) is re-executed against Module 03's runtime before reporting, while negative security bounds (e.g., active S-box lower bounds) are certified via Lean 4's LRAT checker.
5. **License-Clean IPC Boundary (`06`):** The core ProofOven Rust workspace stays **MIT**. Permissive solvers (`egg`, `Z3`, `Bitwuzla`, `CaDiCaL`, `HiGHS`, `SCIP`, `Lean 4`, `VCVio`, `Aeneas`, `arkworks`, `plonky3`) integrate directly or via Tier-1 packages; LGPL/GPL/Sage/commercial tools (`fplll`, `flatter`, `msolve`, `CLAASP`, `CASCADA`, `lattice-estimator`, `FLINT`, `Gurobi`) run strictly behind versioned subprocess/IPC workers (Tier-2 optional packs).
6. **Zero-False-Positive Soundness & Regression Gate (`08`):** Every PR/Nightly/Weekly build enforces Lean 4 metatheory + `AxiomAudit`, 100% kill-rate across 14 proof/protocol mutation operators, NIST/RFC/Wycheproof KATs, 56 Broken/Weak/Strong primitive verdicts, 18 cross-tool benchmarks, and the 24-protocol exotic completeness scorecard.

---

## 6. Build-vs-Reuse Summary (From 49+ Tool Web Survey)

Full details live in [`06-rust-runtime-and-integrations/web-tooling-report.md`](06-rust-runtime-and-integrations/web-tooling-report.md).

| Domain | Build Custom in ProofOven | Reuse / Wrap Directly | Benchmark Against |
| :--- | :--- | :--- | :--- |
| **Language & IR** | `.oven` syntax, dependent-lite + linear quantum + cost typechecker, 3-layer IR, adequacy gate | `salsa`, `chumsky`/`rowan` (CST) | `Cryptol`, `hacspec`/`hax` |
| **Proof Kernel & Rewriting** | Minimal Lean 4 reactive package + graded-cost kernel, `egg` crypto rewrite rules, CEGIS sim templates | **Lean 4 + Mathlib4**, **`egg` / `egglog`**, **`VCVio`** (bidirectional interop bridge) | `EasyCrypt`, `EasyUC`, `EasyPQC`, `qrhl-tool`, `SSProve`, `IPDL`, `CryptHOL`, `Squirrel`, `CryptoVerif` |
| **Solvers & Falsification** | Bit/Word & Protocol IR encoders, reduction falsifier, Horn/MSR search | **`Z3`**, **`cvc5`**, **`Bitwuzla`**, **`CaDiCaL`/`Kissat`** (`rustsat`), **`HiGHS`** (`good_lp`), **`SCIP`** | `ProVerif`, `Tamarin`, `Verifpal` |
| **Symmetric & Algebraic Cryptanalysis** | Unified cryptanalysis orchestrator, witness verifier, LRAT-to-Lean exporter | **`flatter`**, **`fplll`**, **`msolve`**, **`FLINT`**, **`lattice-estimator`**, **`CryptographicEstimators`** | `CLAASP`, `CASCADA`, `CryptoSMT`, `YAARX` |
| **Fast Execution & Stdlib** | Multi-party scheduler, time-travel tracer, LaTeX compiler | `rayon`, `pulp`, `rtrb`, `curve25519-dalek`, `arkworks`, `bulletproofs`, `ml-kem`, `plonky3`, `tfhe-rs` (gated) | `Jasmin`, `HACL*`, `Fiat-Crypto` |
| **Code Verification & GUI** | Tauri 2 Studio, 2-way node canvas, trace/proof/complexity views | **Tauri 2**, **React Flow**, **`Aeneas` + `Charon`** (optional Rust-to-Lean verification) | `SAW` |

---

## 7. Phased Implementation Roadmap (Essentials vs. Phase 2 vs. Long Vision)

See **[`ROADMAP.md`](ROADMAP.md)** for the full multi-year timeline, **Core Loop Essentials vs. Phase 2 vs. Nice-to-Haves** priority matrix, and Go/No-Go exit gates. At a glance:

- **Tier 1 — Core Loop & Essentials (Phases 0–2, V0.1–V1.0, Months 1–9):** `.oven` L0–L3 progressive formalization, `ProofOven.kitchen`/`proofoven.lock`, Rust workspace (`salsa`, `eval`, `latex`, `falsify`, `rewrite`, `prover`, `lean-bridge`), thin early **`oven lsp`**, precompiled `ProofOven.Kernel` `.olean` cache (`oven toolchain`), rich **`oven` CLI & `ratatui` TUI** (`oven compile`, `oven roast`/`sweep`/`trace`, `oven cook`, and flagship **`oven bake`** emitting `BAKED`/`PAR-BAKED`/`UNDERBAKED`/`BURNT (WEAK)`/`BURNT`/`RAW` verdicts with hop autopsy, assumption-mismatch diagnostics, and repair recipes), multi-party views & Overleaf-ready `cryptocode` fragments, Model Adequacy Gate, bounded SMT falsifier + `ReductionFalsifier`, binder-safe zero-loss `egg` E-graph rewriter + sliced Lean 4 `StatePkg` core (`SSP_Realizes`/`Sim_Secure`, explicit `.oven` `simulator` blocks), dual-metric (`br-fixed`/`mw-workfactor`) asymptotic-to-concrete refinement, 14 soundness mutation operators (100% kill-rate), and certified benchmarks (`OTP`/`Shamir` IT, `PRF→IND-CPA`, `ElGamal/DDH`, `Schnorr/FS`, and full multi-round **`PSI-CA` / `PSI-SUM`**).
- **Tier 2 — Phase 2 Platform Expansion (Phases 3–4, V1.5–V2.0, Months 10–19):** Full `BitWordIR` + `HiGHS` MILP search → `CaDiCaL` SAT/LRAT Lean 4 `MinTrailActiveSBoxes` certification; Key/Value cryptanalysis (CRT/Coppersmith/Wiener/DLOG/`flatter`/`fplll`) exposed via **`oven attack`/`burn`** (with terminal active S-box heatmaps) & **`oven estimate --plot`** (Braille bit-security curves); automated **CEGIS simulator synthesis**; PQC `lattice-estimator` + ML-KEM/ML-DSA/SLH-DSA + QROM Layer-1 `AuditedQromLayer1` O2H; bidirectional `VCVio` bridge; **Tauri 2 Visual Studio GUI** (`oven studio`); 56-case Broken/Weak/Strong suite & upstream-first reproducible Nix/Docker cross-tool benchmarks (`oven bench`).
- **Tier 3 — Long-Term Vision & Nice-to-Haves (Phase 5, V3.0+, Months 20–30+):** 2-way React Flow node composer & active S-box heatmap, Layer-2 `DensitySem.lean` quantum metatheory + re-entrant asynchronous `UC_Realizes` resumption/coin-tape layer, `msolve` Gröbner/XL attacks, unbounded Horn/MSR engine, full 24-protocol Exotic Completeness Suite (`oven exotic-scorecard`: iO, VDFs, QKD, Quantum Money, Mahadev CVQC, Path ORAM, Double Ratchet, MLS, FROST, PPML, Nova), optional Rust codegen (`oven compile --emit rust --verify-aeneas`) → `Charon` → `Aeneas` → Lean 4, federated signed `SecSemVer` package registry (`oven publish`/`audit`/`vendor`), and conference artifact verification CLI/badges (`oven verify-artifact`).

---

## 8. Canonical Validation Benchmarks

| Benchmark | Tests Modules | Target ProofOven Result |
| :--- | :--- | :--- |
| **One-Time Pad & Shamir SS** | 01, 02, 03, 04 | Certified **Perfect IT** (`ε = 0`, unbounded adversary) via E-graph + Lean 4 |
| **PRF → IND-CPA & ElGamal/DDH** | 01, 02, 04 | Fully automatic E-graph game hopping + Lean 4 certificate + concrete bit-security |
| **Schnorr / Fiat–Shamir** | 01, 02, 04, 05 | Lazy RO + forking lemma in Lean 4; Frozen Heart detector catches omitted transcript inputs |
| **Reactive PSI-CA / PSI-SUM** | 01, 02, 03, 04, 05, 07 | Adequacy gate rejects single-round games; falsifier catches `1/4` reduction bug & missing `zkpVfy`; full multi-round simulation certified in Lean 4 + LaTeX export |
| **ML-KEM / FO Transform (QROM)** | 01, 02, 04, 06 | Module-LWE ring syntax, QROM O2H reduction, `lattice-estimator` classical (`2^{0.292\beta}`) & quantum (`2^{0.265\beta}`) bit-security |
| **Reduced-Round DES / SPECK / ChaCha** | 01, 02, 03, 05, 07 | Step-by-step S-box/ARX trace + heatmap; MILP/SAT differential/RX trails + Lean 4 LRAT active S-box lower bound |
| **Weak RSA / Biased ECDSA** | 05 | Automatic CRT/Håstad, Coppersmith, Wiener, and `flatter` HNP key recovery with re-executed witnesses |
