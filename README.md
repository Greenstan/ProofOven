<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/logo-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/logo.svg">
    <img alt="ProofOven" src="assets/logo.svg" width="460">
  </picture>
</p>

**ProofOven** is an all-inclusive cryptographic specification language, multi-party simulator, automated proof-of-security checker, cryptanalysis engine, and visual studio built with a high-performance **Rust compiler & solver workspace** backed by a **Lean 4 + Mathlib** certifying core so it can do nerdy stuff _blazingly_ fast .

## Master Specification & Module Plans

Start with the master specification **[`specs/SPEC.md`](specs/SPEC.md)** and the prioritized long-vision execution plan **[`specs/ROADMAP.md`](specs/ROADMAP.md)** (Core Loop Essentials vs. Phase 2 vs. Nice-to-Haves).

| Module | Directory & Plans |
| :--- | :--- |
| **01. Language, Grammar & Unified Typed IR** | [`specs/01-language-and-ir/plan.md`](specs/01-language-and-ir/plan.md) · [`grammar-and-proof-dsl.md`](specs/01-language-and-ir/grammar-and-proof-dsl.md) · [`textbook-and-research-coverage.md`](specs/01-language-and-ir/textbook-and-research-coverage.md) |
| **02. Stdlib, Primitives & Assumptions** | [`specs/02-stdlib-primitives-and-assumptions/plan.md`](specs/02-stdlib-primitives-and-assumptions/plan.md) · [`catalog.md`](specs/02-stdlib-primitives-and-assumptions/catalog.md) |
| **03. Multi-Party Execution, Simulation & LaTeX** | [`specs/03-execution-simulation-and-latex/plan.md`](specs/03-execution-simulation-and-latex/plan.md) |
| **04. Security Prover, Lean Kernel & Complexity** | [`specs/04-security-prover-and-complexity/plan.md`](specs/04-security-prover-and-complexity/plan.md) · [`lean-kernel-plan.md`](specs/04-security-prover-and-complexity/lean-kernel-plan.md) |
| **05. Cryptanalysis & Attack Engine** | [`specs/05-cryptanalysis-engine/plan.md`](specs/05-cryptanalysis-engine/plan.md) |
| **06. Rust Runtime, Rich CLI/TUI & Tooling** | [`specs/06-rust-runtime-and-integrations/plan.md`](specs/06-rust-runtime-and-integrations/plan.md) · [`cli-plan.md`](specs/06-rust-runtime-and-integrations/cli-plan.md) · [`web-tooling-report.md`](specs/06-rust-runtime-and-integrations/web-tooling-report.md) |
| **07. Visual Studio / GUI Workbench** | [`specs/07-gui-and-visual-studio/plan.md`](specs/07-gui-and-visual-studio/plan.md) |
| **08. Verification, Benchmarks & Exotic Test Suite** | [`specs/08-verification-and-test-suite/plan.md`](specs/08-verification-and-test-suite/plan.md) · [`benchmark-and-exotic-matrix.md`](specs/08-verification-and-test-suite/benchmark-and-exotic-matrix.md) |

## Additional Documentation

- [`docs/architecture.md`](docs/architecture.md) — Early architecture summary
- [`docs/alternatives.md`](docs/alternatives.md) — High-level tool comparison matrix
- [`docs/case-study-i-psi-ca.md`](docs/case-study-i-psi-ca.md) — Benchmark #1 proof audit (Incremental PSI-CA)

## Repository Layout

- `assets/` — Brand logo (`logo.svg`, `logo-dark.svg`) and standalone icon (`icon.svg`)
- `specs/` — Master specification (`SPEC.md`), prioritized timeline (`ROADMAP.md`), and 8 modular engineering plans + web tooling & benchmark matrices
- `docs/` — Overview docs and case studies
- `compiler/` — *(planned)* 10-crate Rust compiler, execution, prover, cryptanalysis, and LaTeX workspace
- `lean/` — *(planned)* Lean 4 + Mathlib certifying core (reactive packages, IT/stat/comp bounds, QROM/O2H, LRAT checker, VCVio bridge)
- `benchmarks/` — Target validation benchmarks (`i-psi-ca/`, `symmetric/`)

## License

TBD (Core Rust workspace designed for MIT / Apache-2.0 with subprocess/IPC isolation for LGPL/GPL external solvers)
