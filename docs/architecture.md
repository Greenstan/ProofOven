# ProofOven Architecture

## Core Design Principles

1. **Build on Lean 4, don't re-invent a theorem-prover kernel.** Lean 4 + Mathlib provides a tiny trusted kernel, finite probability/measure theory, algebra, polynomials, and groups.
2. **One core abstraction for game-based, simulation-based, and IT security:**
   - Reactive stateful **Packages** (oracle interfaces + persistent state + optional cost/query grading).
   - A **game** is a closed composition of packages.
   - A **reduction** is a wrapper/context around an interface.
   - **Real vs. Ideal simulation** is proving `Real(Π, A) ≈_ε Ideal(F, Sim(A))`.
   - **Information-theoretic security** is the special case with zero computational assumption terms and unbounded adversary runtime (`runtime = ⊤`):
     - Perfect security: `ε = 0`
     - Statistical security: `TVD(Real, Ideal) ≤ ε`
3. **First-class adequacy checking:** Instead of letting authors define ad-hoc games, the user specifies `(F, Π, ThreatModel)` and ProofOven deterministically synthesizes the required theorem statement (e.g., forcing multi-round simulation when `F` is stateful and reactive).
4. **Deterministic, LLM-free proof & attack search:**
   - **E-graphs / equality saturation** for commuting independent samples, lazy/eager RO sampling, bijective blinding, and assumption matching.
   - **Template-based CEGIS** for canonical simulators.
   - **Bounded Model Checking + SMT** for protocol attack traces (replay, missing `zkpVfy`, cross-round leakage).
   - **MILP / SAT / CP** for symmetric cryptanalysis (differential/linear trails, boomerang, active S-box lower bounds).
5. **Four representations per built-in primitive:**
   Every native stdlib primitive carries:
   - Fast executable code (Rust codegen for test vectors & benchmarks),
   - Cryptanalysis solver encoding (SAT/MILP/SMT models, DDT/LAT tables),
   - Rewrite rules (for deterministic E-graph game hopping),
   - Formal Lean 4 interface & lemmas (for certificate verification).

## Three-Layer Verification Pipeline

```text
Layer 1: Specification & Model Adequacy Checker
         (Generates the required theorem from Π, F, ThreatModel;
          enforces protocol-to-experiment consistency and required
          primitive interfaces such as Extract for KnowledgeSoundness)
                       │
                       ▼
Layer 2: Deterministic Search & Solver Backends (Rust)
         (E-graph rewriting, hybrid lifting, SMT falsification,
          MILP/SAT symmetric cryptanalysis)
                       │ emits checkable certificates
                       ▼
Layer 3: Lean 4 Certifying Core
         (Verifies every hop, coupling, bound, and solver certificate)
```

## Runtime Execution & Memory-Safety Architecture

ProofOven strictly separates **fast concrete execution** (`proofoven-eval`, `oven cook --to bin`) from **formal proof certification** (`TypedIR` → `egg` → Lean 4 kernel):

1. **100% Safe Rust Core (`#![forbid(unsafe_code)]`):** The parser, IR, AST evaluator, Bytecode VM, stdlib, rewriter, prover, and generated `cook --to rust` output forbid `unsafe` code.
2. **Structurally Acyclic Values (Zero Reference-Cycle Leaks):** Runtime values carry no interior mutability (`RefCell`/`Mutex`), and copy-on-write (`Arc`) collection sharing cannot form reference cycles—guaranteeing deterministic deallocation with zero memory leaks.
3. **Bounded Resource & Fuel Budgets:** Execution enforces hard limits on call depth, loop steps, heap allocations, and optional lookup/code caches so untrusted or runaway scripts terminate cleanly with diagnostics.
4. **Isolated Optional Acceleration:** Hardware/GPU kernels (`wgpu`) and any future feature-gated Cranelift JIT (`proofoven-jit`) are isolated in dedicated crates behind strict safety boundaries, never touch proof terms, and are differentially verified bit-for-bit against the safe reference evaluator. *(See [`specs/06-rust-runtime-and-integrations/plan.md`](../specs/06-rust-runtime-and-integrations/plan.md) §2.5 for the full staged optimization & verification plan.)*

## MVP Benchmark Proofs

1. **PRF → IND-CPA encryption** (basic package composition & game hopping)
2. **ElGamal / DDH** (algebraic bijection & group theory)
3. **Fiat–Shamir / Schnorr** (lazy random oracle + rewinding / forking lemma)
4. **I-PSI-CA-E** (multi-round reactive simulation with malicious `S` and malicious `L`, catching both single-round modeling gaps and Appendix A reduction bugs)
5. **One-Time Pad / Shamir Secret Sharing** (perfect IT security, `ε = 0`, unbounded adversary)
6. **Reduced-round DES / ChaCha / SPECK** (Bit/Word IR + MILP/SAT differential trail search)
