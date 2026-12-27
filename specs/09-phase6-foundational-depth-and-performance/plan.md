# Phase 6 — Foundational Proof Depth, Security-Preserving Codegen & Performance Leadership (V3.5+)

> **Objective:** Elevate ProofOven from an integrated cryptographic workbench to a **peer-reviewable foundational verifier and highest-throughput engine** — matching or outperforming specialized tools (**EasyCrypt**, **HOPSCOTCH**, **VCVio/ArkLib**, **Clutch**, **Jasmin/OwlC**, **Tamarin/DeepSec**, **AC4/Picus**, **CLAASP**) on **both** mathematical soundness/completeness and wall-clock speed, without sacrificing `.oven`'s single-file ergonomics or zero-Mathlib fast Tier-A kernel.

---

## 1. Strategic Motivation (Literature Gap Closure)

Phase 6 directly closes the highest-leverage soundness, completeness, and scalability gaps identified against 2024–2026 cryptographic verification literature:

| Literature Benchmark | Core Technique / Strength | Phase 6 Deliverable in ProofOven |
| :--- | :--- | :--- |
| **HOPSCOTCH** (`arXiv:2608.06261`, 2026) & **ProofFrog** (v0.6, 2026) | Explicit adversary-synthesizing game-hop soundness + state abstraction + direct game-AST canonicalization | Pillar 6.1: Lower `.oven` `game` ASTs directly into `StatePkg`/`PRHL`, auto-diff adjacent game ASTs, and remove `proofoven-rewrite` from the TCB via deep-embedded `CryptoExpr` replay |
| **Clutch** (Gregersen et al., POPL 2024) | Asynchronous probabilistic couplings & presampling tapes | Pillar 6.1: Presampling-tape combinators in `PRHL.lean` for lazy-vs.-eager RO and out-of-order sampling hops |
| **Jasmin ML-KEM** (Arranz-Olmos et al., `arXiv:2511.11292`, 2025) & **OwlC** (CMU / Verus) | Coinductive ITree semantics for rejection sampling; compiler-preserved security & constant-time assembly | Pillar 6.1 & 6.3: Coinductive sub-distribution / ITree semantics for almost-sure termination (`SampleNTT`), assembly-level CT audit (`div`/`jcc`/secret-indexed loads), and certified `cook --to rust --certify` |
| **SAPIC+**, **DeepSec**, **Squirrel**, **Tamarin** (Meier 2013) | Unbounded trace/observational equivalence (privacy/unlinkability) & CCSA symbolic-computational bridge | Pillar 6.2: Clean-room Rust trace-equivalence mode (`rayon` + partial-order reduction) targeting 5×–30× speedup over Haskell/Maude & OCaml baselines |
| **`egglog`** (PLDI 2023) & **MBA E-Graphs** (2024) | Relational Datalog + equality saturation for stateful frames & Mixed Boolean-Arithmetic | Pillar 6.4: Relational `egglog` backend (150+ Lean-verified rules, `< 25 ms` saturation) with stateful frame & freshness side conditions |
| **AC4** (`arXiv:2403.15676`, 2024–2025) & **CryptoLine** | Degree-stratified linear-first elimination (~70% linear ZK templates) + hybrid CAS/SMT | Pillar 6.4: Sparse $\mathbb{F}_p$ Gaussian elimination ahead of `qf_ff.rs` Buchberger + simultaneous under- and over-constrained checking |
| **CLAASP** (TII) | Broad symmetric trail suite (impossible diff, boomerang MILP, division property, rotational-XOR) | Pillar 6.4: Native Rust + bundled `CaDiCaL`/`HiGHS` + `wgpu` implementation at 50×–200× CLAASP speed with Lean-checked LRAT optimality bounds |
| **`libcrux` Audits** (2025–2026) | Bugs survive at verification seams (wrappers, SIMD fallbacks, deserialization) | Pillar 6.3: Zero-seam differential parity tests across VM ↔ `cook --to rust` ↔ `pulp` SIMD ↔ `wgpu` GPU + strict trust-badge honesty |

---

## 2. Pillar-by-Pillar Architecture

### Pillar 6.1 — Zero-TCB Deep-Embedded Rewrite Replay & Semantic Game Lowering
1. **Deep-Embedded `CryptoExpr` Replay in `lean/ProofOven/Kernel/HopProof.lean`:**
   - Replace string-only `beforeExp`/`afterExp` equality checks in `replayRewriteSteps` with a deep-embedded Lean `CryptoExpr` AST + verified pattern-match and substitution engine over all 120+ canonical rules.
   - **Soundness Payoff:** Eliminates `proofoven-rewrite` (`egg`/`egglog`) entirely from the L3 Trusted Computing Base (TCB) — a buggy Rust rewriter can never forge an accepted L3 certificate.
2. **Direct `.oven` Game AST Canonicalization & Lowering (`proofoven-prover` + `proofoven-lean-bridge` + `StatePkg.lean`):**
   - Add ProofFrog-style AST canonicalization (alpha-renaming, dead-code elimination, independent-statement commuting, branch normalization) between adjacent `game H_i` and `game H_{i+1}` definitions so equivalent games verify automatically without manual `by egg(lhs, rhs)` strings.
   - Lower stateful `.oven` `game` bodies into `ProofOven.Kernel.StatePkg` / `GradedComp` terms in Lean 4, proving `BadEventEvidence.identicalOutside`, `StatisticalEvidence`, and `ReductionEvidence` **directly over the compiled game semantics** via HOPSCOTCH-style state abstraction and explicit adversary-synthesizing soundness theorems.
3. **Asynchronous Presampling Couplings (`PRHL.lean`) & Almost-Sure Termination (`ITree`):**
   - Add `Clutch`-style presampling tapes to `PRHL.lean` so lazy-vs.-eager Random Oracle and adaptive-sampling hops verify compositionally.
   - Add bounded/coinductive sub-distribution limit semantics (isolated in a Tier-A/B Lean module) so rejection-sampling primitives like NIST FIPS 203 `MLKEM` (`SampleNTT`) have faithful probabilistic termination semantics.
4. **Live Upstream Lean 4 Ecosystem Bridge (`EcosystemBridges.lean`):**
   - Keep Tier-A `ProofOven.Kernel` zero-Mathlib (`< 1.0 s` warm check), while synchronizing opt-in bridges against upstream `VCVio`, `ArkLib`, and `CompPoly` so Mathlib-heavy SNARK/PCS proofs (FRI, STIR, sum-check) compose cleanly.

### Pillar 6.2 — Unbounded Observational/Trace Equivalence & Symbolic–Computational Bridge
1. **Clean-Room Rust Trace-Equivalence Solver (`proofoven-symbolic` / Phase 5 MSR extension):**
   - Extend the Tier-0 pure-Rust (`#![forbid(unsafe_code)]`) MSR + Horn-Clause engine from reachability (secrecy/authentication) to **observational and trace equivalence** (unlinkability, anonymity, vote privacy, PSI privacy, strong secrecy).
   - Use arena-allocated constraint graphs, finite-variant DH/XOR/pairing unification, partial-order reduction (POR), and `rayon` parallel heuristic portfolios.
   - **Performance Target:** **5×–30× faster** than Haskell+Maude Tamarin diff-mode and OCaml DeepSec on standard corpora with zero external runtime dependencies.
2. **Squirrel-Inspired CCSA IR Sharing:**
   - Share a single protocol IR between symbolic falsification/trace equivalence and computational game-hopping reductions so researchers never write two diverging models of the same protocol.

### Pillar 6.3 — Security-Preserving Codegen & Assembly-Level Constant-Time Verification
1. **Full Assembly-Level Constant-Time Audit (`scripts/check_binary_ct.sh` + CI):**
   - Add `#[inline(never)]` audit entrypoints covering all secret-handling operations in `P256`, `Ristretto255`, `BLS12_381`, `MLKEM`, `AES`, and `ChaCha20`.
   - Upgrade binary disassembly inspection beyond `div`/`idiv` to flag **secret-dependent conditional jumps (`jcc`/`cbz`/`cbnz`)** and **secret-indexed memory loads** in release binaries, paired with `dudect` Welch's *t*-tests (`|t| < 4.5`) and optional `ctgrind`/Valgrind taint checks.
2. **Certified Codegen (`oven cook --to rust --certify`) & Zero-Seam Parity:**
   - Emit machine-checkable functional-equivalence and constant-time proof obligations alongside `rust_codegen.rs` output (verifiable via Lean 4 translation validation or optional Verus / `@pack/verify-rust` Aeneas).
   - Enforce automated **zero-seam differential parity** (`AST == Fast VM == cook --to rust == pulp SIMD == wgpu GPU`) on every primitive, wrapper, and deserialization edge case (closing `libcrux`-style wrapper/fallback seam risks).

### Pillar 6.4 — Relational `egglog`, Linear-First `AC4` ZK & Full Symmetric Trail Coverage
1. **True Relational `egglog` + MBA Simplification (`proofoven-rewrite`):**
   - Migrate from expression-only `egg` to relational `egglog` so stateful frame facts (`fresh(r)`, `disjoint(dom(T1), dom(T2))`, `indep(x, y)`) and Mixed Boolean-Arithmetic (MBA) bitvector rules fire automatically during both proof search and pre-codegen optimization.
   - **Target:** 150+ Lean-verified rules (100% 1-to-1 bijection lock), `< 25 ms` saturation, bounded arena memory ceiling.
2. **Linear-First `AC4` ZK Verifier + Hybrid CAS/SMT (`proofoven-solver::qf_ff` + `proofoven-cryptanalysis::zk_detectors`):**
   - Implement sparse Gaussian elimination over $\mathbb{F}_p$ ahead of bounded Buchberger Gröbner / SAT solving — resolving the ~70% linear circuit constraints in microseconds before handing reduced nonlinear cores to `qf_ff.rs` (with optional `@pack/smt` `cvc5` / `@pack/groebner` `msolve` escalation).
   - Report **both** under-constrained (non-unique witness) and over-constrained (unsatisfiable) circuits with concrete dual-witness or UNSAT certificates.
3. **CLAASP-Parity Symmetric Cryptanalysis at Native Rust Speed:**
   - Extend `symmetric_trails` with **impossible-differential**, **boomerang/BCT MILP**, **rotational-XOR**, and **division-property** encodings backed by bundled `CaDiCaL`/`HiGHS` and `wgpu` Tier-B sweeps.
   - **Performance Target:** **50×–200× faster** than Python/SageMath CLAASP while producing Lean-verified LRAT optimality certificates.

---

## 3. Correctness, Completeness & Performance Benchmarks

| Dimension | Benchmark / Baseline | Phase 6 Target | Verification Gate |
| :--- | :--- | :--- | :--- |
| **L3 TCB & Rewrite Soundness** | `proofoven-rewrite` vs. Lean `HopProof` | `proofoven-rewrite` fully outside TCB; 150+ rules checked by Lean AST replay | `oven mutate --suite soundness` (20/20 KILLED); `0` `sorry`, `0` custom axioms |
| **Semantic Game Lowering** | EasyCrypt / HOPSCOTCH / ProofFrog | 5+ end-to-end protocols (`OTP`, `ElGamal/DDH`, `EtM IND-CCA`, `Schnorr/FS`, `PSI-CA`) proved directly from `.oven` game ASTs | `< 2.0 s` warm Lean verification; zero manual S-expr rewrite strings |
| **Symbolic Trace Equivalence** | Tamarin diff-mode & DeepSec | **5×–30× faster** on Needham–Schroeder, TLS 1.3, Signal/Noise, private auth, PSI-CA | 100% differential verdict match in CI against `.spthy`/`.pv`/DeepSec corpora |
| **ZK Circuit Verification** | AC4 / Picus / `zkbugs` | **≥95% solved rate**, `< 1 s` median on linear-dominant R1CS/PLONKish circuits | Dual-witness re-execution for under-constrained; UNSAT cert for over-constrained |
| **Symmetric Trail Search** | CLAASP (Python/SageMath) | **50×–200× faster** across differential, linear, boomerang, impossible-diff & division trails | Concrete trail re-execution + Lean-verified LRAT lower bounds |
| **Constant-Time & Execution** | Native Rust / `dudect` / LLVM asm | `0` secret `div`/`jcc`/table-loads; `dudect` `|t| < 4.5`; zero-seam VM=Rust=SIMD=GPU parity | Automated `./scripts/check_binary_ct.sh` + cross-backend differential fuzz suite |

---

## 4. Phase 6 Go/No-Go Exit Gates

1. **Zero-TCB Kernel Gate:** Deep-embedded `CryptoExpr` replay in `HopProof.lean` accepts 100% of valid traces and rejects tampered rule applications; `OTP`, `ElGamal/DDH`, `EtM IND-CCA`, `Schnorr/FS`, and `PSI-CA` compile directly from `.oven` game bodies into Lean `StatePkg`/`PRHL` theorems with `0` `sorry` and `< 2.0 s` warm check.
2. **Relational & Equivalence Gate:** `egglog` reaches 150+ Lean-verified rules in `< 25 ms`; clean-room Rust trace-equivalence engine matches Tamarin/DeepSec verdicts at ≥5× speedup; `AC4` linear-first ZK verifier passes the `zkbugs` + Circom/Halo2 benchmark suite at ≥95% solved rate.
3. **Zero-Seam CT & Performance Gate:** Full assembly-level CT inspection (`div`/`jcc`/secret loads) + `dudect` (`|t| < 4.5`) pass on all core EC/PQC/symmetric primitives; `cook --to rust --certify` passes translation validation; reproducible benchmark suite confirms ProofOven matches or outperforms peer tools on both speed and LOC/ergonomics.
