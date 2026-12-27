# ProofOven Architecture

## Core Design Principles

1. **Build on Lean 4, don't re-invent a theorem-prover kernel.** Lean 4 provides a tiny trusted kernel for finite probability/measure theory, algebra, polynomials, and groups — with **251 audited kernel theorems** across `ProofOven.Kernel`, Layer-2 **`ProofOven.DensitySem`** (**97 theorems** discharging semi-classical SC-O2H & Unruh O2H quantum random-oracle bounds), **`ProofOven.Kernel.AsyncUC`** (**24 theorems** for asynchronous universal composability), `ProofOven.Metatheory`, and `ProofOven.Interop` compiling cleanly over pure `Init` with zero `sorry`.
2. **One core abstraction for game-based, simulation-based, and IT security:**
   - Reactive stateful **Packages** (oracle interfaces + persistent state + optional cost/query grading).
   - A **game** is a closed composition of packages.
   - A **reduction** is a wrapper/context around an interface.
   - **Real vs. Ideal simulation** is proving `Real(Pi, A) ~=_eps Ideal(F, Sim(A))`.
   - **Information-theoretic security** is the special case with zero computational assumption terms and unbounded adversary runtime (`runtime = inf`):
     - Perfect security: `eps = 0`
     - Statistical security: `TVD(Real, Ideal) <= eps`
3. **First-class adequacy checking:** Instead of letting authors define ad-hoc games, the user specifies `(F, Pi, ThreatModel)` and ProofOven deterministically synthesizes the required theorem statement via **Adequacy Gates 1–6** (including multi-round reactive simulation and Mobile/Cohort adversary checks).
4. **Deterministic, LLM-free proof & attack search:**
   - **E-graphs / equality saturation (`egg`)** for commuting independent samples, lazy/eager RO sampling, bijective blinding, and assumption matching (backed by **120/120 Lean-verified rewrite rules** with zero-`sorry` `RewriteSoundness` theorems in Lean 4).
   - **`Owl`-style static info-flow pre-pass** for rapid detection of un-blinded secret leaks before heavy proof search.
   - **Template-based CEGIS** for canonical simulator synthesis.
   - **Tier-0 Clean-Room Symbolic Protocol Engine (`symbolic_msr`):** Pure-Rust Horn-Clause saturation + Stateful Multiset Rewriting (MSR) engine for unbounded-session secrecy, injective agreement, and stateful protocol counterexamples (no GPL dependencies).
   - **Bounded Model Checking + SMT + Pure-Rust `proofoven-solver` (CDCL/1-UIP/LRAT/`QF_BV`)** for protocol attack traces (replay, missing `zkpVfy`, Frozen Heart, concurrent ROS, under-constrained ZK circuits).
   - **MILP (`HiGHS`) / SAT (`CaDiCaL` + `rustsat`) / CP** for symmetric cryptanalysis (differential/linear trails, boomerang, active S-box lower bounds with LRAT certification).
5. **Four representations per built-in primitive:**
   Every native stdlib primitive carries:
   - Fast executable code (safe Rust VM + codegen for test vectors & benchmarks),
   - Cryptanalysis solver encoding (SAT/MILP/SMT models, DDT/LAT tables),
   - Rewrite rules (for deterministic E-graph game hopping),
   - Formal Lean 4 interface & lemmas (for certificate verification).

## Three-Layer Verification Pipeline

```text
Layer 1: Specification, Info-Flow & Model Adequacy Checker (Gates 1–6)
         (Owl-style secret-taint pre-pass; generates the required theorem
          from Pi, F, ThreatModel; enforces protocol-to-experiment identity
          via BLAKE3(TypedIR), Mobile/Cohort gates, and required primitive
          interfaces such as Extract for KnowledgeSoundness)
                       |
                       v
Layer 2: Deterministic Search, Symbolic & Solver Backends (Rust)
         (120/120 Lean-verified E-graph rewrites, hybrid lifting, CEGIS
          simulator synthesis, Tier-0 Horn-Clause + Stateful MSR symbolic
          engine `symbolic_msr`, SMT/ZK/ROS falsification, pure-Rust
          proofoven-solver CDCL/QF_BV, bundled CaDiCaL/HiGHS cryptanalysis)
                       | emits checkable certificates
                       v
Layer 3: Lean 4 Certifying Core (251 audited kernel theorems, zero sorry)
         (Verifies every hop, PRHL coupling, bound, LRAT proof, Layer-2
          ProofOven.DensitySem [97 theorems: SC-O2H & Unruh O2H],
          ProofOven.Kernel.AsyncUC [24 theorems], and #print axioms hygiene;
          bridges to VCVio, SampCert, CompPoly, ArkLib)
```

## Runtime Execution & Memory-Safety Architecture

ProofOven strictly separates **fast concrete execution** (`proofoven-eval`, `oven cook --to bin`) from **formal proof certification** (`TypedIR` -> `egg` -> Lean 4 kernel):

1. **100% Safe Rust Core (`#![forbid(unsafe_code)]`):** The parser, IR, AST evaluator, Bytecode VM, stdlib, rewriter, prover, solver, and generated `cook --to rust` output forbid `unsafe` code.
2. **Structurally Acyclic Values (Zero Reference-Cycle Leaks):** Runtime values carry no interior mutability (`RefCell`/`Mutex`), and copy-on-write (`Arc`) collection sharing cannot form reference cycles — guaranteeing deterministic deallocation with zero memory leaks.
3. **Bounded Resource & Fuel Budgets:** Execution enforces hard limits on call depth, loop steps, heap allocations, and optional lookup/code caches so untrusted or runaway scripts terminate cleanly with diagnostics.
4. **Constant-Time Verification (`dudect` + Release Disassembly Audit):** Cryptographic kernels and generated Rust artifacts (`oven cook --to rust --certify`) undergo statistical `dudect` Welch $t$-test timing-leakage checks paired with automated release-binary disassembly audits checking for secret-dependent branches or variable-time instructions.
5. **Isolated Optional Acceleration:** Hardware/GPU kernels (`wgpu`) and any optional Tier-2 solver packs (`@pack/*`) are isolated behind strict safety or subprocess/IPC boundaries, never touch Lean proof terms directly, and are differentially verified bit-for-bit against the safe reference evaluator. *(See [`specs/06-rust-runtime-and-integrations/plan.md`](https://github.com/Greenstan/ProofOven/blob/main/specs/06-rust-runtime-and-integrations/plan.md#25-safety-first-vm-native-codegen--optional-jit-optimization-plan) for the staged optimization & verification plan.)*

## Workbench, Notebook & Conference Artifact Ecosystem

- **`oven studio`** — Standalone Tauri 2 desktop workbench (`studio/`) with a live Visual Protocol Flow Diagram, 2-way CST-synced `ProtocolNodeComposer`, clickable AES 4×4 `ActiveSBoxHeatmap`, and 41-primitive searchable stdlib picker.
- **`oven kernel`** — Literate `.oven.md` notebook executor and Jupyter kernelspec bridge (`--install-jupyter` / `--stdio`).
- **`oven exotic-scorecard`** — Evaluates the 24-protocol Exotic Completeness Matrix (`EX-01`..`EX-24`) across the 5-Axis 0–20 rubric.
- **`oven verify-artifact`** — End-to-end conference artifact verifier emitting BLAKE3-stamped `ArtifactBadgeV1` receipts (`Gold / Certified`, `Silver / Functional`, `Failed`) and editorial SVG badges.

## Core Benchmark Proofs

1. **PRF -> IND-CPA encryption** (basic package composition & game hopping)
2. **ElGamal / DDH** (algebraic bijection & group theory)
3. **Fiat-Shamir / Schnorr** (lazy random oracle + rewinding / forking lemma + ROS detection)
4. **Multi-Round PSI-CA** (stateful reactive simulation with malicious Client and malicious Server, catching single-round modeling gaps and invalid guessing reductions — see [Case Study: Multi-Round PSI-CA](case-study-psi-ca.md))
5. **One-Time Pad / Shamir Secret Sharing** (perfect IT security, `eps = 0`, unbounded adversary)
6. **Reduced-round AES / DES / ChaCha / SPECK** (`BitWordIR` + MILP/SAT/`QF_BV` differential trail search + LRAT bounds)

## Further Reading

- [Lean 4 — The Lean Theorem Prover & Programming Language](https://lean-lang.org/)
- [Brzuska et al. — State-Separating Proofs (ePrint 2018/306)](https://eprint.iacr.org/2018/306)
- [Willsey et al. — egg: Fast and Extensible Equality Saturation (POPL 2021)](https://egraphs-good.github.io/)
- [wgpu — Cross-Platform Safe Rust GPU API](https://wgpu.rs/)
