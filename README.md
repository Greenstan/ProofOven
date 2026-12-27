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

## Documentation & Guides

- **[`docs/README.md`](docs/README.md)** — Full 7-part language, stdlib, protocol, ZKP, proof-baking, cryptanalysis, and `oven` CLI user guide
- **[`docs/architecture.md`](docs/architecture.md)** — Core design, three-layer verification pipeline, and safety-first runtime architecture
- **[`docs/alternatives.md`](docs/alternatives.md)** — High-level tool comparison matrix
- **[`docs/case-study-i-psi-ca.md`](docs/case-study-i-psi-ca.md)** — Benchmark #1 proof audit (Incremental PSI-CA)
- **[`benchmarks/phase01_cross_tool/RESULTS.md`](benchmarks/phase01_cross_tool/RESULTS.md)** — Cross-tool LOC, runtime, CPU, and RSS benchmarks (ProofOven vs. Python, Rust, Cryptol, EasyCrypt, ProVerif)

## Repository Layout

- `assets/` — Brand logo (`logo.svg`, `logo-dark.svg`) and standalone icon (`icon.svg`)
- `compiler/` — 9-crate Rust workspace (`syntax`, `ir`, `eval` + Bytecode VM, `rewrite` + 33 `egg` rules, `prover`, `lean-bridge`, `cryptanalysis`, `latex`, `cli` `oven`)
- `lean/` — Lean 4.16.0 certifying core (`ProofOven.Kernel` + `ProofOven.Metatheory` with 33 zero-`sorry` `RewriteSoundness` theorems & compile-time `AxiomAudit`)
- `docs/` — 7-part user guide, architecture overview, alternatives, and case studies
- `specs/` — Master specification (`SPEC.md`), prioritized timeline (`ROADMAP.md`), and 8 modular engineering plans + safety-first optimization & benchmark matrices
- `editors/` — Syntax highlighting & icon themes for VS Code, Neovim, and Git (`bat` / `git-delta` + `.gitattributes` for GitHub)
- `tests/` — Phase 0–1 language/protocol/algorithm suite & Phase 2 crypto ergonomics test corpus (`tests/phase02_ergonomics/`)
- `benchmarks/` — Target validation benchmarks (`i-psi-ca/`, `phase01_cross_tool/`)
- `ProofOven.kitchen` — Project manifest (`.kitchen` TOML-syntax config)

## License

Core Rust workspace designed for `MIT OR Apache-2.0` with strict subprocess/IPC isolation for external LGPL/GPL solvers.
