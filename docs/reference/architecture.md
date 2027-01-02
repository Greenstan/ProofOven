# ProofOven Architecture

## Core Design Principles

1. **Build on Lean 4, don't re-invent a theorem-prover kernel (with a fast independent Rust pre-filter).** Lean 4 (`v4.16.0`) provides a tiny trusted kernel over pure `Init` (zero Mathlib) with **878 audited theorems** (`oven audit-axioms --lean-root lean`, 0 forbidden axioms, 0 `sorry`) across `ProofOven.Kernel` (including `CoreV3`, `CoreV3Mac`, `CoreV3Sim`, `CoreV3Hybrid`, `CoreV3Correct`, `Lrat`, `PRHL`, `CryptoExpr`, and `AsyncUC`), Layer-2 `ProofOven.DensitySem`, `ProofOven.Metatheory` (**153/153** `RewriteSoundness` and `GameIrSoundness`), and `ProofOven.Interop`. **`proofoven-certcheck`** (zero internal `proofoven-*` dependencies, `#![forbid(unsafe_code)]`, `wasm32`-clean) mirrors the kernel as a fast pure-Rust **pre-filter** in `oven bake` (`~39 µs` V1 kernel check, no Lean install required), but **Lean-kernel trust requires live Lean 4 verification (`--certify-lean` / `--certify-both`)**.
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
   - **E-graphs / equality saturation (`egg`)** for commuting independent samples, lazy/eager RO sampling, bijective blinding, and assumption matching (backed by **153/153 Lean-verified rewrite rules** with zero-`sorry` `RewriteSoundness` theorems in Lean 4).
   - **`Owl`-style static info-flow pre-pass** for rapid detection of un-blinded secret leaks before heavy proof search.
   - **Template-based CEGIS** for canonical simulator synthesis.
   - **Reference Symbolic Protocol Engines (`proofoven-engines`, GPL subprocess-isolated):** **Tamarin `1.12.0` + Maude `3.5.1`** (primary `REFERENCE` default) and **ProVerif `2.05`** (secondary `REFERENCE` cross-check) invoked strictly as external subprocesses with O12 vacuity/duality/symmetry guards and no silent fallback when absent. Pure-Rust Horn-Clause + Stateful Multiset Rewriting (`symbolic_msr`) and `trace_equiv` run as **`EXPERIMENTAL` (`--engine native`) / `SHADOW`** only.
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
         (153/153 Lean-verified E-graph rewrites, hybrid lifting, CEGIS
          simulator synthesis, `proofoven-engines` subprocess-isolated
          REFERENCE adapters [Tamarin 1.12.0 + Maude 3.5.1, ProVerif 2.05,
          Z3 5.5.0], EXPERIMENTAL/SHADOW native `symbolic_msr` &
          `trace_equiv`, SMT/ZK/ROS falsification, pure-Rust
          proofoven-solver CDCL/QF_BV/AC4, bundled CaDiCaL/HiGHS)
                       | emits canonical V1 / V2 / V3 ProofCertificate JSON
                       v
Layer 3: Dual L3 Certification Core (Rust Pre-Filter + Live Lean 4)
         - Fast pre-filter: `proofoven-certcheck` (zero internal
           `proofoven-*` deps, `#![forbid(unsafe_code)]`, `wasm32`,
           V1/V2/V3 verification, standalone `oven verify-cert`)
         - Kernel trust (`--certify-lean` / `--certify-both`): live Lean 4
           v4.16.0 (878 audited theorems, 0 forbidden axioms, 0 `sorry`,
           153/153 `RewriteSoundness`, V3 kernels `CoreV3`, `CoreV3Mac`,
           `CoreV3Sim`, `CoreV3Hybrid`, `CoreV3Correct`, `Lrat`, `PRHL`,
           `CryptoExpr`, V2 `GameIr`/`GameIrSoundness`, `AsyncUC`,
           `DensitySem`; pure-Rust certcheck alone is a pre-filter)
```

## 16-Crate Workspace & Spec 17 Architecture

The Rust compiler workspace (`compiler/`, `v0.5.2`) comprises **16 crates**: `syntax`, `ir`, `eval`, `rewrite`, `solver`, `estimators`, `lattice`, `prover`, `certcheck`, `lean-bridge`, `cryptanalysis`, **`engines` (`proofoven-engines`)**, `latex`, **`pipeline` (`proofoven-pipeline`)**, `cli` (`oven`), and `proofoven-wasm`.

- **Shared Pure Core (`proofoven-pipeline`):** Pure, WASM-compatible verification pipeline crate shared across `oven bake`, `oven verify-artifact`, and `proofoven-wasm` to eliminate frontend verdict/stage drift.
- **External Reference Adapters (`proofoven-engines`):** Unified `EngineRegistry` with trust tiers (`KERNEL`, `REFERENCE`, `EXPERIMENTAL`, `SHADOW`), pinning Tamarin `1.12.0` + Maude `3.5.1`, ProVerif `2.05`, and Z3 `5.5.0` behind GPL/external subprocess isolation, with O12 vacuity/duality guards, `ENGINE-DISAGREEMENT` (exit `6`), and no silent fallback to `EXPERIMENTAL` native engines. See [Engines & Trust](engines-and-trust.md).
- **Explicit Claim Provenance (`ClaimProvenance`):** Every reported claim in `proofoven-ir/src/provenance.rs` carries an explicit provenance tag distinguishing **`Lean-Certified`** (`LeanKernelV3` / `lean-kernel-v3`), **`Externally-Verified`** (`ExternalEngine` / `external-engine`), **`Heuristic/Estimated`** (`HeuristicEstimate` / `heuristic-estimate`), and **`Assumed/Unchecked`** (`AssumedOrUnchecked` / `assumed-or-unchecked`). See [Verdicts & Output](verdicts-and-output.md).
- **Modularity & Anti-Gimmick Invariants:** Production Rust files obey a strict **`<= 1,000` LOC ceiling** (`scripts/check_loc_ceiling.py`, `1,263/1,263` compliant) enforced by `compiler/crates/proofoven-ir/tests/arch_anti_gimmick_tests.rs` (**9/9 invariants**: no `allow_unbound_v1_reduction`, no synthetic internal prefixes, no string-prefix estimator status checks, no Pattern C substring heuristics, zero `.unwrap()`/`.expect()`/`panic!()` in 12 core crates, no `unsafe` in `src/`, no bare `#[ignore]` without `// IGNORED(SPEC17-`, no `HashMap`/`HashSet` in 12 deterministic crates, and no production Rust `src/` file `> 1,000` LOC).
- **Independent `proofoven-certcheck` Pre-Filter (Phase 7 + Spec 17):** Depends on zero internal `proofoven-*` crates, enforces `#![forbid(unsafe_code)]`, compiles cleanly to `wasm32`, and checks `ProofCertificateV1`/`V2`/`V3` (strict RFC 8259 duplicate-key rejection, `deny_unknown_fields`, 153-rule `CryptoExpr` replay, width-checked OTP/masking rules, exact `RatBound` dominance, and LRAT UNSAT proofs). It acts as a **fast pure-Rust pre-filter**; pass `--certify-lean` or `--certify-both` for live Lean 4 kernel trust (verified via Wave C3 32-case bidirectional Rust↔Lean parity and `O6` 12/12 verifier self-mutation).
- **Phase 8 (2-Layer Self-Hosted `.oven` Stdlib):** Higher-level constructions and protocol templates live in embedded `.oven` modules (`compiler/crates/proofoven-eval/stdlib/*.oven`) layered over `#![forbid(unsafe_code)]` Layer-0 Rust kernels.
- **Phase 9 (VM/AOT Optimizations & Cryptanalysis):** Safe VM/AOT optimizations, Benchmarks v2 modernization, and advanced cryptanalysis tracks; see [`specs/11-phase9-vm-optimizations-and-cryptanalysis/plan.md`](https://github.com/Greenstan/ProofOven/blob/main/specs/11-phase9-vm-optimizations-and-cryptanalysis/plan.md).
- **Phase 10–11 & Spec 17 (`ProofCertificateV2` & V3 Semantic Core):** Deep-embeds stateful `GameIr` programs with `FinSPMF` semantics and 8 replayable `PrhlStep` rules (V2), plus 5 V3 semantic Core kernels (`CoreV3`, `CoreV3Mac`, `CoreV3Sim`, `CoreV3Hybrid`, `CoreV3Correct`) with strict `--source` binding, `VerifiedSourceBinding`, and recursive `hop_evidence_has_reduction` checks.

### Kernel, Pipeline & Engine Module Map

| Layer / Crate | Module | Role |
| :--- | :--- | :--- |
| **`proofoven-certcheck`** | `cert/`, `hop.rs`, `crypto_expr/`, `rat.rs`, `lrat.rs` | Pure-Rust V1 pre-filter schema, 153-rule `CryptoExpr` replayer, exact `RatBound` arithmetic, and LRAT UNSAT checker |
| **`proofoven-certcheck`** | `game_ir/`, `hop_v2/`, `cert_v2.rs` | Pure-Rust `GameIr` AST, 8-step `PrhlStep` replayer, 12-rule `HopEvidenceV2` validator, and `ProofCertificateV2` pre-filter mirroring Lean 4 |
| **`proofoven-certcheck`** | `core_v3/`, `core_v3_mac.rs`, `core_v3_sim/`, `core_v3_hybrid.rs`, `core_v3_correct/` | Pure-Rust V3 pre-filter checkers for `ind_cpa_ddh`, `euf_cma`, `simulation`, `hybrid_kem_dem`, and `"correctness"` |
| **`proofoven-pipeline`** | `stage_runner.rs`, `stage_steps.rs`, `claim_*`, `coverage.rs`, `zk_checks.rs`, `diags.rs` | Pure-core WASM-compatible verification pipeline shared across `bake`, `verify-artifact`, and `proofoven-wasm` |
| **`proofoven-engines`** | `registry.rs`, `tamarin/`, `proverif/`, `ir_model/`, `combine/`, `replay/`, `status/` | Subprocess-isolated `REFERENCE` adapters (Tamarin `1.12.0`, Maude `3.5.1`, ProVerif `2.05`), O12 guards, `ToolchainAudit`, and replay checks |
| **`lean/ProofOven/Kernel/`** | `CoreV3.lean`, `CoreV3Mac.lean`, `CoreV3Sim.lean`, `CoreV3Hybrid.lean`, `CoreV3Correct.lean`, `Lrat.lean`, `PRHL.lean`, `CryptoExpr.lean` | Pure-`Init` Tier-A Lean 4 V3 semantic Core kernels, pRHL couplings, presampling, LRAT, and expression replay |
| **`lean/ProofOven/Kernel/`** | `Cert.lean`, `HopProof.lean`, `GameIr.lean`, `HopProofV2.lean`, `HCoeff.lean`, `Indiff.lean`, `Agm.lean`, `TreeForking.lean`, `AsyncUC.lean`, `StatePkg.lean`, `CostExpr.lean` | Pure-`Init` Tier-A V1/V2 certificates, deep-embedded stateful `GameIr`, UC, and specialized proof paradigms |
| **`lean/ProofOven/Metatheory/`** | `RewriteSoundness.lean`, `GameIrSoundness.lean`, `AxiomAudit.lean` | Zero-`sorry` 153/153 rewrite soundness, V2 `GameIr`/`checkHopChainV2_sound` metatheory, and compile-time `#print axioms` audit (`[propext, Classical.choice, Quot.sound]`) |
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

- [Scope & Guarantees](scope-and-guarantees.md) · [Verdicts & Output](verdicts-and-output.md) · [Engines & Trust](engines-and-trust.md)
- [Lean 4 — The Lean Theorem Prover & Programming Language](https://lean-lang.org/)
- [Brzuska et al. — State-Separating Proofs (ePrint 2018/306)](https://eprint.iacr.org/2018/306)
- [Willsey et al. — egg: Fast and Extensible Equality Saturation (POPL 2021)](https://egraphs-good.github.io/)
- [wgpu — Cross-Platform Safe Rust GPU API](https://wgpu.rs/)
