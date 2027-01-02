<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/logo-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/logo.svg">
    <img alt="ProofOven" src="assets/logo.svg" width="460">
  </picture>
</p>

**ProofOven** is an all-inclusive cryptographic specification language, multi-party simulator, automated proof-of-security checker, cryptanalysis engine, and visual studio built with a high-performance **Rust compiler & solver workspace** (`v0.5.2`, 16 crates) backed by a **zero-Mathlib Lean 4 (pure `Init`)** certifying core so it can do nerdy stuff _blazingly_ fast.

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
| **17. Verified Reliability & Reference-Engine Alignment** | [`specs/17-verified-reliability/plan/tracker.md`](specs/17-verified-reliability/plan/tracker.md) · [`tcb.md`](specs/17-verified-reliability/plan/tcb.md) · [`risks.md`](specs/17-verified-reliability/plan/risks.md) · [`toolchain.md`](specs/17-verified-reliability/plan/toolchain.md) · [`phase-D-audit.md`](specs/17-verified-reliability/reports/phase-D-audit.md) |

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
  - [`architecture.md`](docs/reference/architecture.md) · [`scope-and-guarantees.md`](docs/reference/scope-and-guarantees.md) · [`verdicts-and-output.md`](docs/reference/verdicts-and-output.md) · [`engines-and-trust.md`](docs/reference/engines-and-trust.md) · [`alternatives.md`](docs/reference/alternatives.md) · [`diagnostics.md`](docs/reference/diagnostics.md) · [`case-study-psi-ca.md`](docs/reference/case-study-psi-ca.md) · [`acknowledgments.md`](docs/reference/acknowledgments.md)

## Benchmarks & Verifier Correctness

- **[`benchmarks/v3/RESULTS.md`](benchmarks/v3/RESULTS.md)**: Post-Spec-17 Benchmarks v3 suite (`B1`–`B12`) comparing ProofOven (`0.5.2`) against Python, Rust, C, Bun, live Lean 4.16.0 (`CoreV3` 5-kernel proofs), live Tamarin `1.12.0`, and live ProVerif `2.05`, plus `KI-02` / `audit-axioms` / `mutate` / 1,263-case corpus throughput gates.
- **[`benchmarks/v2/RESULTS.md`](benchmarks/v2/RESULTS.md)**: Historical Benchmarks v2 scaling sweeps (`B1`–`B10`, measured on `oven 0.1.0`).
- **[`benchmarks/v2/correctness_suite/CORRECTNESS_REPORT.md`](benchmarks/v2/correctness_suite/CORRECTNESS_REPORT.md)**: Formal verifier and assumption-perturbation audit covering **50 `.oven` specs** (82 CLI checks: proven strong, broken/rejected, weak/tightness collapse, exotic/mutants, and assumption perturbations) plus **12 symbolic MSR** protocol checks.
- **[`benchmarks/phase01_cross_tool/RESULTS.md`](benchmarks/phase01_cross_tool/RESULTS.md)**: Earlier Phase 0/1 cross-tool baseline (ProofOven vs. Python, Rust, Cryptol, EasyCrypt, ProVerif).

## Repository Layout

- `assets/`: Brand logo (`logo.svg`, `logo-dark.svg`) and standalone icon (`icon.svg`).
- `compiler/`: 16-crate Rust workspace (`v0.5.2`, `<= 1,000` LOC ceiling across all `1,263/1,263` production Rust files via `scripts/check_loc_ceiling.py`, 9/9 `arch_anti_gimmick_tests` invariants): `syntax`, `ir`, `eval` (Bytecode VM + embedded Layer-1 self-hosted `.oven` stdlib), `rewrite` (**153** `egg` rules in 1-to-1 bijection with Lean 4), `solver` (CDCL/LRAT/`QF_BV`/`QF_LRA`/`QF_UFLIA`/`AC4` `QF_FF`), `estimators`, `lattice`, `prover` (direct game-AST lowering, exact rational bound algebra), `certcheck` (independent `#![forbid(unsafe_code)]` `wasm32`-clean fast pure-Rust pre-filter with zero internal `proofoven-*` deps; live Lean 4 via `--certify-lean` / `--certify-both` is required for Lean-kernel trust), `lean-bridge`, `cryptanalysis` (`EXPERIMENTAL`/`SHADOW` native `symbolic_msr`, `trace_equiv`, symmetric trails, ZK/reduction falsifiers), **`proofoven-engines`** (GPL subprocess-isolated `REFERENCE` adapters for **Tamarin `1.12.0` + Maude `3.5.1`** and **ProVerif `2.05`**, plus Z3 `5.5.0`), `latex`, **`proofoven-pipeline`** (pure-core WASM-compatible pipeline shared across `bake`, `verify-artifact`, and `proofoven-wasm`), `cli` (`oven`), and `proofoven-wasm`.
- `lean/`: Zero-Mathlib Lean 4 (`v4.16.0`, pure `Init`) certifying core across 6 libraries (`ProofOven.Kernel` with `CoreV3`, `CoreV3Mac`, `CoreV3Sim`, `CoreV3Hybrid`, `CoreV3Correct`, `CryptoExpr`, `GameIr`, `HopProofV2`, `PRHL`, `Lrat`, `HCoeff`, `Indiff`, `Agm`, and `AsyncUC`; `ProofOven.Metatheory` with **153/153** `RewriteSoundness` and `GameIrSoundness`; `ProofOven.Interop` with `EcosystemBridges` and `AeneasCertCheck`; `ProofOven.Measure`; `ProofOven.Quantum`; and `ProofOven.DensitySem`): **878 audited theorems** (`oven audit-axioms --lean-root lean`, 0 forbidden axioms, 0 `sorry`).
- `studio/`: Tauri 2 desktop workbench (`oven studio`) with interactive protocol flow diagrams, 2-way CST-synced composer, and AES S-box heatmap.
- `website/`: Static documentation site and client-side WASM playground built with TanStack Start, TanStack Router, TanStack Table, Bun, and Shiki.
- `docs/`: 4-track modular documentation (`guide/`, `stdlib/`, `cli/`, `reference/`).
- `specs/`: Master specification (`SPEC.md`), prioritized roadmap (`ROADMAP.md`), modular engineering plans (Phases 0–9), and **Spec 17 (`specs/17-verified-reliability/`)** with O1–O12 oracles, 1,263-case labelled corpus, and gate audit reports.
- `research/`: Curated reference papers on e-graphs, Lean 4 game-hopping, ZK circuit verification, Jasmin/HACL\*, and symbolic protocol analysis.
- `editors/`: Syntax highlighting and icon themes for VS Code, Neovim, and Git (`bat` / `git-delta` + `.gitattributes` for GitHub).
- `tests/`: Phases 0–8 test corpus backed by **2,345 workspace release tests** covering language, protocols, algorithms, ergonomics, ZK/ROS, cryptanalysis, the 24-protocol Exotic Completeness Suite (`EX-01`..`EX-24`), Phase 6 fixtures (`tests/phase06/` for direct game-AST lowering, `--pillar equiv` RFID unlinkability, L3 `h_coeff`/`indiff`/`AGM` proofs, and `oven resolve` stubs), Phase 7 `proofoven-certcheck` differential parity, and Phase 8 self-hosted `.oven` stdlib parity & mutant fixtures (`tests/phase08/`).
- `benchmarks/`: Benchmarks v3 (`v3/` with `B1`–`B12` live formal/symbolic/throughput gates) and historical Benchmarks v2 (`v2/` with `B1`–`B10` sweeps and 50-case correctness suite), plus `psi/`, `symmetric/`, `phase01_cross_tool/`, and `phase04_cross_tool/`.
- `ProofOven.kitchen`: Project manifest (`.kitchen` TOML-syntax config).

## License

ProofOven is released under the [MIT License](LICENSE). Copyright (c) 2026 Jaffer Mahdi.

Strict subprocess/IPC isolation is maintained for external LGPL/GPL solvers.
