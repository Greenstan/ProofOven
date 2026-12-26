# ProofOven

**ProofOven** is a unified cryptographic specification, verification, adequacy-checking, and cryptanalysis framework designed to verify both **game-based** and **simulation-based (UC / Constructive Cryptography)** security—alongside **information-theoretic**, **statistical**, and **computational** bounds.

## Vision & Architecture

Rather than writing a brand-new interactive theorem prover kernel from scratch, ProofOven uses a **custom textbook-style crypto DSL + Rust compiler & solver engines** backed by **Lean 4 + Mathlib** as the certifying referee:

```text
  User's custom syntax (e.g., .cryp)
  ├── Bit/Word IR   (S-boxes, ARX, rounds, GF(2ⁿ))
  ├── Algebraic IR  (fields, groups, polynomials, lattices)
  └── Protocol IR   (parties, reactive state, F, Π, threat model)
                │
                ▼
     Compiler & Analysis Engine (Rust)
     ├── Adequacy & Bound Checker (blocks weak single-round shortcuts)
     ├── E-Graph / Rewrite Engine (deterministic game hopping, IT blinding)
     ├── Falsification Engine (SMT / bounded model checking / CEGIS)
     ├── Symmetric Cryptanalysis Engine (MILP / SAT / CP trail search)
     └── (Optional) Native Rust Codegen for executable specs & tests
                │
                ▼
        Lean 4 Certifying Core
        (Reactive Packages, pRHL, Simulation, Cost-Graded Bounds)
```

## Repository Layout

- `docs/` — Architecture blueprint, tool comparison matrix, and case studies
  - [`docs/architecture.md`](docs/architecture.md) — Core IR, engines, and staged roadmap
  - [`docs/alternatives.md`](docs/alternatives.md) — Comparison & reuse strategy across VCVio, EasyCrypt, SSProve, IPDL, CryptHOL, Cryptol, Aeneas, etc.
  - [`docs/case-study-i-psi-ca.md`](docs/case-study-i-psi-ca.md) — Proof audit of Incremental PSI-CA (why automated adequacy + proof checking catches both modeling and reduction bugs)
- `compiler/` — *(planned)* Rust frontend (lexer, parser, typechecker, typed IR, E-graph & solver encoders)
- `lean/` — *(planned)* Minimal Lean 4 certifying library (reactive packages, IT/statistical/computational bounds, checked certificates)
- `specs/` — *(planned)* Native batteries-included primitive & ideal functionality library
- `benchmarks/` — Target benchmarks driving the MVP design:
  - `benchmarks/i-psi-ca/` — Multi-round reactive simulation benchmark (I-PSI-CA-E / I-PSI-CA-BF)
  - `benchmarks/symmetric/` — Reduced-round symmetric trail-search benchmarks (DES / ChaCha / SPECK)

## Roadmap

1. **Stage 1 (Core):** Unified IR + Reactive Packages in Lean 4 + adequacy checker enforcing simulation-based definitions for stateful multi-round protocols.
2. **Stage 2 (Automation):** Deterministic E-graph rewriting (framing, lazy/eager RO, bijective blinding, bad-event, hybrid lifting) + exact concrete bound algebra.
3. **Stage 3 (Falsification):** Bounded SMT/symbolic protocol attack finder (replay, malleability, missing `zkpVfy`, broken reduction branches).
4. **Stage 4 (Symmetric & Codegen):** Bit/Word IR with MILP/SAT trail search + optional Rust codegen / Aeneas bridge.
5. **Stage 5 (Paper Auditing):** LaTeX/PDF-to-DSL front-end where ProofOven acts as a strict automated reviewer referee.

## License

TBD
