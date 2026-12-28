# ProofOven Architecture

## Core Design Principles

1. **Build on Lean 4, don't re-invent a theorem-prover kernel (with a fast independent Rust mirror).** Lean 4 provides a tiny trusted kernel for finite probability/measure theory, algebra, polynomials, and groups, with **251 audited kernel theorems** across `ProofOven.Kernel`, Layer-2 **`ProofOven.DensitySem`** (**97 theorems** discharging semi-classical SC-O2H & Unruh O2H quantum random-oracle bounds), **`ProofOven.Kernel.AsyncUC`** (**24 theorems** for asynchronous universal composability), `ProofOven.Metatheory` (**152/152** `RewriteSoundness`), and `ProofOven.Interop` compiling cleanly over pure `Init` with zero `sorry`. In Phase 7, **`proofoven-certcheck`** (the 14th workspace crate: zero internal `proofoven-*` dependencies, `#![forbid(unsafe_code)]`, `wasm32`-clean) mirrors `ProofOven.Kernel` 1-to-1 as the default L3 verifier in `oven bake` (`39 µs` kernel check, no Lean install required), backed by live differential parity against Lean 4 across **304 all-152-rule checks** and **77 corpus certificates**.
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
   - **E-graphs / equality saturation (`egg`)** for commuting independent samples, lazy/eager RO sampling, bijective blinding, and assumption matching (backed by **152/152 Lean-verified rewrite rules** with zero-`sorry` `RewriteSoundness` theorems in Lean 4).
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
         (152/152 Lean-verified E-graph rewrites, hybrid lifting, CEGIS
          simulator synthesis, Tier-0 Horn-Clause + Stateful MSR symbolic
          engine `symbolic_msr`, trace equivalence `--pillar equiv`,
          SMT/ZK/ROS falsification, pure-Rust proofoven-solver CDCL/QF_BV/AC4,
          bundled CaDiCaL/HiGHS cryptanalysis)
                       | emits canonical ProofCertificateV1 / ProofCertificateV2 JSON
                       v
Layer 3: Dual L3 Certification Core (Rust Default + Opt-In Lean 4)
         - Default: `proofoven-certcheck` (independent 14th crate, zero
           internal `proofoven-*` deps, `#![forbid(unsafe_code)]`, `wasm32`,
           39 us kernel check, V1 + V2 `GameIr`/pRHL verification,
           standalone `oven verify-cert`)
         - Opt-in (`--certify-lean` / `--certify-both`): live Lean 4 kernel
           (251+ audited theorems, 152/152 `RewriteSoundness`, V2 `GameIr` /
           `HopProofV2` / `GameIrSoundness`, `AeneasCertCheck` refinement
           contract, Layer-2 `ProofOven.DensitySem` [97 theorems], `AsyncUC`
           [24 theorems], `#print axioms` hygiene; 1-to-1 differential parity)
```

## 14-Crate Workspace & Phase 7–10 Architecture

The Rust compiler workspace (`compiler/`) comprises **14 crates**: `syntax`, `ir`, `eval`, `rewrite`, `solver`, `estimators`, `lattice`, `prover`, `certcheck`, `lean-bridge`, `cryptanalysis`, `latex`, `cli` (`oven`), and `proofoven-wasm`.

- **Phase 7 (Independent `proofoven-certcheck` Verifier):** `proofoven-certcheck` depends on zero internal `proofoven-*` crates, enforces `#![forbid(unsafe_code)]`, compiles cleanly to `wasm32`, and checks a `ProofCertificateV1` in `39 µs` (strict RFC 8259 duplicate-key rejection, `deny_unknown_fields`, 152-rule `CryptoExpr` replay, exact `RatBound` dominance, axiom-cone check, and LRAT UNSAT proofs). It runs by default in `oven bake` (`--certify-rust`) and standalone via `oven verify-cert`; pass `--certify-lean` for live Lean 4 verification or `--certify-both` to enforce 1-to-1 Rust + Lean 4 differential agreement (verified across 304 all-152-rule checks and 77 corpus certificates).
- **Phase 8 (2-Layer Self-Hosted `.oven` Stdlib):** Higher-level constructions and protocol templates live in embedded `.oven` modules (`compiler/crates/proofoven-eval/stdlib/*.oven`: `HMAC_SHA256`, `AES_{CTR,OFB,CFB,CMAC}`, `Shamir`, `ElGamal`, `Rabin`, `GoldwasserMicali`, `Paillier`, `RSA_{OAEP,PSS}`, `VDF`, `TLP`, `AdaptorSig`, `BroadcastEnc`, `TraitorTracing`, and `std.proto.{PSI, PSI_CA, PSI_SUM, OT, NSL, TLS13}`) layered over `#![forbid(unsafe_code)]` Layer-0 Rust kernels. Phase 8 validates **12,298 1-to-1 Rust parity checks** and **8/8 L3 `--certify-both` certifications**.
- **Phase 9 (VM/AOT Optimizations & Cryptanalysis):** Safe VM/AOT optimizations (`O1`–`O6`), Benchmarks v2 modernization (`B1`–`B14`), and advanced cryptanalysis tracks (multivariate Coppersmith, bounded protocol symbolic checker, generic symmetric front-end, SIQS); see [`specs/11-phase9-vm-optimizations-and-cryptanalysis/plan.md`](https://github.com/Greenstan/ProofOven/blob/main/specs/11-phase9-vm-optimizations-and-cryptanalysis/plan.md).
- **Phase 10 (`ProofCertificateV2` Kernel Soundness):** Deep-embeds stateful `GameIr` programs with `FinSPMF` semantics and 8 replayable `PrhlStep` rules across both Lean 4 and `proofoven-certcheck`, replacing V1 boolean-trusted fields with structural AST checks (`is_identical_until_bad`, reduction/simulator private-state isolation, `PrBadProof`, `StatRuleV2`, `HybridLiftV2`, and live-audited `LeanWitnessV2`), backed by zero-`sorry` `GameIrSoundness` and the `AeneasCertCheck` refinement contract.

### Kernel & Certificate Verifier Module Map

| Layer / Crate | Module | Role |
| :--- | :--- | :--- |
| **`proofoven-certcheck`** | `cert.rs`, `hop.rs`, `crypto_expr.rs`, `rat.rs`, `lrat.rs` | Pure-Rust V1 certificate schema, 152-rule `CryptoExpr` replayer, exact `RatBound` arithmetic, and LRAT UNSAT checker |
| **`proofoven-certcheck`** | `game_ir.rs`, `hop_v2.rs`, `cert_v2.rs` | Pure-Rust `GameIr` AST, 8-step `PrhlStep` replayer, 12-rule `HopEvidenceV2` validator, and `ProofCertificateV2` verifier mirroring Lean 4 1-to-1 |
| **`lean/ProofOven/Kernel/`** | `Cert.lean`, `HopProof.lean`, `CryptoExpr.lean`, `PRHL.lean`, `Lrat.lean`, `HCoeff.lean`, `Indiff.lean`, `Agm.lean`, `TreeForking.lean`, `AsyncUC.lean`, `StatePkg.lean`, `CostExpr.lean` | Pure-`Init` Tier-A Lean 4 kernel modules for V1 certificates, pRHL couplings, presampling, LRAT, UC, and specialized proof paradigms |
| **`lean/ProofOven/Kernel/`** | `GameIr.lean`, `HopProofV2.lean` | Deep-embedded stateful `GameIr`, `FinSPMF` semantics, 8 `PrhlStep` transitions, and `ProofCertificateV2.check` / `checkHopChainV2` |
| **`lean/ProofOven/Metatheory/`** | `RewriteSoundness.lean`, `GameIrSoundness.lean`, `AxiomAudit.lean` | Zero-`sorry` 152/152 rewrite soundness, V2 `GameIr`/`checkHopChainV2_sound` metatheory, and compile-time `#print axioms` audit (`[propext, Classical.choice, Quot.sound]`) |
| **`lean/ProofOven/Interop/`** | `EcosystemBridges.lean`, `AeneasCertCheck.lean` | Bridges to `VCVio`/`SampCert`/`CompPoly`/`ArkLib`, plus `CertCheckV2Refinement` / `refinement_soundness` paired with `scripts/verify_certcheck_aeneas.sh` |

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
