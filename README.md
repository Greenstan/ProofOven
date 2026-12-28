<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/logo-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/logo.svg">
    <img alt="ProofOven" src="assets/logo.svg" width="460">
  </picture>
</p>

**ProofOven** is an all-inclusive cryptographic specification language, multi-party simulator, automated proof-of-security checker, cryptanalysis engine, and visual studio built with a high-performance **Rust compiler & solver workspace** backed by a **Lean 4 + Mathlib** certifying core so it can do nerdy stuff _blazingly_ fast.

note: In baking _proofing_ is the process of letting the dough rise a bit before putting it in the oven. It therefore has a double meaning. 

## Master Specification & Module Plans

Start with the master specification **[`specs/SPEC.md`](specs/SPEC.md)** and the execution roadmap **[`specs/ROADMAP.md`](specs/ROADMAP.md)** (Phases 0–8 shipped; Phase 9 planned).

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
| **09. Phase 6: Foundational Depth & Performance** | [`specs/09-phase6-foundational-depth-and-performance/plan.md`](specs/09-phase6-foundational-depth-and-performance/plan.md) |
| **10. Phase 8: Self-Hosted Certified Stdlib** | [`specs/10-phase8-self-hosted-verified-stdlib/plan.md`](specs/10-phase8-self-hosted-verified-stdlib/plan.md) |
| **11. Phase 9: VM/AOT Optimizations & Cryptanalysis** | [`specs/11-phase9-vm-optimizations-and-cryptanalysis/plan.md`](specs/11-phase9-vm-optimizations-and-cryptanalysis/plan.md) |

## Documentation & Guides

ProofOven's documentation is split into **four tracks** and powers the static site and WASM playground in [`website/`](website/) (built with TanStack Start, TanStack Router, TanStack Table, Bun, and Shiki; run `cd website && bun install && bun run dev` locally):

- **[`docs/README.md`](docs/README.md)**: Documentation landing page and 5-minute quickstart (Caesar, Crypto Math, PSI-CA, and Schnorr).
- **Track 1: Language & Proof Guide (`docs/guide/`)**
  - [`01-syntax-and-basics.md`](docs/guide/01-syntax-and-basics.md) · [`02-functions-and-pipelines.md`](docs/guide/02-functions-and-pipelines.md) · [`03-protocols-and-scenarios.md`](docs/guide/03-protocols-and-scenarios.md) · [`04-zkp-and-contracts.md`](docs/guide/04-zkp-and-contracts.md) · [`05-proofs-and-baking.md`](docs/guide/05-proofs-and-baking.md) · [`06-cryptanalysis-and-bench.md`](docs/guide/06-cryptanalysis-and-bench.md)
- **Track 2: Standard Library & Security Profiles (`docs/stdlib/`)**
  - [`docs/stdlib/README.md`](docs/stdlib/README.md): **Master Security Matrix**, import map, and Security & Industry Profile Cards for every primitive (math, bytes, RNG, hashing, symmetric, EC/PK, PQC, MPC/PSI, ZKP, `std.adv.*` frontier crypto, classical/legacy, and assumptions).
- **Track 3: CLI, Pantry & Editors (`docs/cli/`)**
  - [`commands.md`](docs/cli/commands.md) · [`pantry-and-kitchen.md`](docs/cli/pantry-and-kitchen.md) · [`editors-and-lsp.md`](docs/cli/editors-and-lsp.md)
- **Track 4: Architecture, Diagnostics & Case Studies (`docs/reference/`)**
  - [`architecture.md`](docs/reference/architecture.md) · [`alternatives.md`](docs/reference/alternatives.md) · [`diagnostics.md`](docs/reference/diagnostics.md) · [`case-study-psi-ca.md`](docs/reference/case-study-psi-ca.md) · [`acknowledgments.md`](docs/reference/acknowledgments.md)

## Benchmarks & Verifier Correctness

- **[`benchmarks/v2/RESULTS.md`](benchmarks/v2/RESULTS.md)**: Benchmarks v2 scaling sweeps (`B1`–`B10`) comparing ProofOven VM/AOT against Python, Rust, C, Bun, Lean 4, and Z3 across classical ciphers, from-scratch AES-128, AEAD/hash, P-256/Shamir, PSI-CA, ML-KEM-768, BLS12-381/FROST, Traitor Tracing/IPFE, VDF/Path ORAM, and formal verification.
- **[`benchmarks/v2/correctness_suite/CORRECTNESS_REPORT.md`](benchmarks/v2/correctness_suite/CORRECTNESS_REPORT.md)**: Formal verifier and assumption-perturbation audit covering **50 `.oven` specs** (82 CLI checks: proven strong, broken/rejected, weak/tightness collapse, exotic/mutants, and assumption perturbations) plus **12 symbolic MSR** protocol checks.
- **[`benchmarks/phase01_cross_tool/RESULTS.md`](benchmarks/phase01_cross_tool/RESULTS.md)**: Earlier Phase 0/1 cross-tool baseline (ProofOven vs. Python, Rust, Cryptol, EasyCrypt, ProVerif).

## Repository Layout

- `assets/`: Brand logo (`logo.svg`, `logo-dark.svg`) and standalone icon (`icon.svg`).
- `compiler/`: 14-crate Rust workspace (`syntax`, `ir` + `oven resolve` property-directed primitive resolver, `eval` + Bytecode VM + Phase 8 embedded Layer-1 self-hosted `.oven` stdlib across 13 `.oven` modules with 13,195+ 1-to-1 Rust parity checks and 13/13 L3 `--certify-both` certifications / 18 L3 certs, `rewrite` + 152 `egg` rules, `solver` CDCL/LRAT/`QF_BV`/`AC4` linear-first `QF_FF`, `estimators`, `lattice`, `prover` with direct game-AST lowering & 20/20 soundness mutants, `certcheck` independent `#![forbid(unsafe_code)]` `wasm32`-clean L3 verifier with zero internal `proofoven-*` deps, `39 µs` kernel check, `ProofCertificateV1` and Phase 10 `ProofCertificateV2` (`GameIr` stateful pRHL kernel + dual Rust/Lean 4 V2 verification via `--cert-v2`), 1-to-1 Lean 4 differential parity across 304 all-152-rule checks + 77 corpus certs, default in `oven bake` with opt-in `--certify-lean` / `--certify-both` and standalone `oven verify-cert`, `lean-bridge`, `cryptanalysis` with Horn/MSR, `trace_equiv` `--pillar equiv`, & Phase 6 symmetric trail engines, `latex`, `cli` `oven`, and `proofoven-wasm`).
- `lean/`: Lean 4.16.0 certifying core across 6 libraries (`ProofOven.Kernel` with zero-TCB `CryptoExpr` replay, `GameIr` stateful pRHL kernel, `HopProofV2`, `PRHL` presampling/`SampleNTT`, `HCoeff`, `Indiff`, `Agm`, and `AsyncUC`; `ProofOven.Metatheory` with 152/152 `RewriteSoundness` and `GameIrSoundness`; `ProofOven.Interop` with `EcosystemBridges` and `AeneasCertCheck`; `ProofOven.Measure`; `ProofOven.Quantum`; and `ProofOven.DensitySem`), with zero `sorry` and compile-time `AxiomAudit`.
- `studio/`: Tauri 2 desktop workbench (`oven studio`) with interactive protocol flow diagrams, 2-way CST-synced composer, and AES S-box heatmap.
- `website/`: Static documentation site and client-side WASM playground built with TanStack Start, TanStack Router, TanStack Table, Bun, and Shiki.
- `docs/`: 4-track modular documentation (`guide/`, `stdlib/`, `cli/`, `reference/`).
- `specs/`: Master specification (`SPEC.md`), prioritized roadmap (`ROADMAP.md`), and 11 modular engineering plans (Phases 0–9).
- `research/`: Curated reference papers on e-graphs, Lean 4 game-hopping, ZK circuit verification, Jasmin/HACL\*, and symbolic protocol analysis.
- `editors/`: Syntax highlighting and icon themes for VS Code, Neovim, and Git (`bat` / `git-delta` + `.gitattributes` for GitHub).
- `tests/`: Phases 0–8 test corpus backed by **657 release tests** covering language, protocols, algorithms, ergonomics, ZK/ROS, cryptanalysis, the 24-protocol Exotic Completeness Suite (`EX-01`..`EX-24`), Phase 6 fixtures (`tests/phase06/` for direct game-AST lowering, `--pillar equiv` RFID unlinkability, L3 `h_coeff`/`indiff`/`AGM` proofs, and `oven resolve` stubs), Phase 7 `proofoven-certcheck` differential parity, and Phase 8 self-hosted `.oven` stdlib parity & mutant fixtures (`tests/phase08/`).
- `benchmarks/`: Benchmarks v2 (`v2/` with `B1`–`B10` sweeps and 50-case correctness suite), plus `psi/`, `symmetric/`, `phase01_cross_tool/`, and `phase04_cross_tool/`.
- `ProofOven.kitchen`: Project manifest (`.kitchen` TOML-syntax config).

## License

ProofOven is released under the [MIT License](LICENSE). Copyright (c) 2026 Jaffer Mahdi.

Strict subprocess/IPC isolation is maintained for external LGPL/GPL solvers.
