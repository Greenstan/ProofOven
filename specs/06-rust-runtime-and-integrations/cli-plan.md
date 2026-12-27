# ProofOven Module 6 — Rich CLI & Terminal Workbench Specification (`oven` / `proofoven-cli`)

> **Parent Module:** [`specs/06-rust-runtime-and-integrations/plan.md`](plan.md) (`crates/proofoven-cli`)  
> **Companion Plans:** Master Spec ([`specs/SPEC.md`](../SPEC.md)), Timeline & Priority Tiers ([`specs/ROADMAP.md`](../ROADMAP.md)), Prover & Adequacy ([`specs/04-security-prover-and-complexity/plan.md`](../04-security-prover-and-complexity/plan.md)), Cryptanalysis ([`specs/05-cryptanalysis-engine/plan.md`](../05-cryptanalysis-engine/plan.md)), Visual Studio ([`specs/07-gui-and-visual-studio/plan.md`](../07-gui-and-visual-studio/plan.md)), Verification Suite ([`specs/08-verification-and-test-suite/plan.md`](../08-verification-and-test-suite/plan.md)).  
> **Binary Name:** `oven` (canonical short command) with `proofoven` installed as an identical alias/symlink.

---

## 1. Architectural Placement & Design Philosophy

Because ProofOven deliberately ships the **Tauri 2 Visual Studio GUI in Phase 4 (V2.0)** so the core language, execution engine, adequacy gate, and Lean 4 kernel prove out first (`ROADMAP.md` Risk Control #1), **`proofoven-cli` (`oven`) is the primary daily-driver user interface for Phases 0–3 (V0.1–V1.5)** and the permanent automation, CI, SSH/cluster, and power-user interface thereafter.

### Why `proofoven-cli` Lives in Module 06 (With This Dedicated Sub-Plan)
- `crates/proofoven-cli` is crate #13 of the Module 06 Rust workspace (13 core crates + optional feature-gated `proofoven-jit` = 14), sitting directly atop `proofoven-gui-core` (shared `salsa` incremental DB, cancellation tokens, streaming `rtrb` trace rings, and supervised IPC worker pools).
- Keeping the CLI strictly as a thin, zero-logic presentation and orchestration shell over the shared Rust crates guarantees **identical semantics** across CLI, TUI, CI, LSP, and the Phase-4 Tauri 2 Studio.

### Core UX Principles
1. **Rich by Default, Never Plain-Text Dumps:** Interactive terminals receive structured Unicode box-drawing cards, 24-bit TrueColor / 256-color semantic palettes, annotated multi-span source diagnostics, live multi-stage progress pipelines, Unicode game-hop trees, terminal color-block active S-box heatmaps, and Braille-dot bit-security curves—plus an optional full-screen interactive **`--tui`** workbench (`ratatui`) for exploring proof DAGs, traces, and attacks without leaving the terminal.
2. **Oven-Themed Verdicts Mapped 1-to-1 to Formal Semantics:** Every `oven bake` run terminates in an unmistakable, color-coded oven verdict (**`BAKED`**, **`PROOFED`**, **`PAR-BAKED`**, **`UNDERBAKED`**, **`BURNT (WEAK)`**, **`BURNT`**, or **`RAW`**) that maps deterministically to ProofOven's formal L0–L3 levels, Adequacy Gate, Cryptanalysis Witness Verifier, Lean 4 Kernel, and Concrete Bit-Security Engine.
3. **Forensic Clarity When Something Burns:** Whenever a protocol is **`BURNT`** (broken or weak) or **`UNDERBAKED`**, the CLI shows *exactly* how it broke: the failing game-hop edge, which assumption failed to discharge the reduction (and why), any re-executed concrete attack/counterexample witness, the bottleneck assumption & tightness gap, and an actionable crypto-native repair recipe.
4. **Scriptable & CI-Native:** Automatically degrades gracefully when piped or under `NO_COLOR=1`, and supports `--format json` and `--format sarif` with stable, distinct process exit codes for GitHub Actions, GitLab CI, and conference artifact evaluation.

---

## 2. The Oven Verdict System (Formal Semantics & Exit Codes)

The oven theme is not cosmetic—each verdict is a strict, machine-checkable semantic contract shared between `oven bake`, `oven test`, and CI gates:

| Oven Verdict | Terminal Badge & Palette | Formal Semantic Meaning | Exact Trigger Conditions | Exit Code |
| :--- | :--- | :--- | :--- | :---: |
| **`BAKED`** | `✓ BAKED` *(Warm Gold / Emerald)* | **Certified Secure** under declared assumptions & threat model | **L3** complete: zero `admit_hop`, Lean 4 kernel verified, `#print axioms` clean, AND either Information-Theoretic ($\varepsilon = 0$ / stat $\ge \lambda_{\text{target}}$) OR Computational with $\lambda_{\text{prov}} \ge \lambda_{\text{target}}$ (classical & quantum when `--quantum`). | `0` |
| **`PROOFED`** | `◌ PROOFED` *(Warm Dough / Beige)* | **Runs Clean, Not Certified** (no attacks found) | Stages 1–3 found no obstruction, but certification did not happen: L0–L2 run, or L3 without a verified Lean 4 certificate (`--no-lean`, Lean workspace missing). `oven bake` is the only command that may award `BAKED`; `check`/`lint`/`estimate` report a `status` (`✓ OK` / `⚠ N WARNINGS` / `✓ MEETS TARGET`) instead. | `0` *(or `2` with `--strict`)* |
| **`PAR-BAKED`** | `◐ PAR-BAKED` *(Amber / Warm Yellow)* | **Valid Proof Outline / Partial** (no attacks found) | **L2** outline (or Tier-3 Lean fallback): Adequacy Gate passed, checked hops & bound algebra valid, zero attacks found, but $\ge 1$ open `admit_hop` or Lean `sorry` remains. | `0` *(or `2` with `--strict`)* |
| **`UNDERBAKED`** | `◔ UNDERBAKED` *(Tangerine / Cyan-Amber)* | **Inadequate Model / Missing Ingredients / Timeout** | Blocked by **Model Adequacy Gate** (Gates 1–4: stateful single-round collapse, protocol-to-experiment drift, weak primitive capability like `Soundness` instead of `KnowledgeSoundness`, QROM-vs-ROM mismatch, simulator leak), missing assumption declaration, or solver budget exhausted (`Inconclusive`). | `3` |
| **`BURNT (WEAK)`** | `⚠ BURNT (WEAK)` *(Deep Burnt Orange)* | **Weak / Marginal Security** given assumptions & parameters | Proof/reduction is structurally valid (or no concrete break found), **but** concrete bit-security falls below `--target-bits` (e.g., RSA-1024 ~80-bit, 3DES Sweet32 $2^{32}$, small LWE ~71-bit, or **tightness collapse** where $q_H$/$\delta$-round/forking loss drops $\lambda_{\text{prov}}$ below target). | `4` |
| **`BURNT`** | `🔥 BURNT` *(Crimson Red)* | **Broken Protocol or Falsified Reduction** | Independently re-executed concrete `AttackWitness` (key/plaintext recovery, forgery, replay, Frozen Heart, nonce reuse, HNP, differential/linear distinguisher), **or** `ReductionFalsifier` counterexample (e.g., reactive `PSI-CA` `1/4` guessing bug), **or** a reduction hop fails because an assumption cannot discharge it (escaping secret, broken inequality, colliding domain tags). | `5` |
| **`RAW`** | `✗ RAW` *(Bright Red)* | **Compilation / Static Typing Failure** | Failed before baking: syntax error, type mismatch, linear quantum cloning (`E_TYPE_LINEAR_USE_AFTER_MOVE`), constant-time secret-branch violation, or invalid IR. | `1` |

---

## 3. Complete CLI Command Taxonomy (`oven` / `proofoven`)

All commands scattered across Modules 01–08 are unified into six clean workflow groups under `oven`:

### 3.1 Group 1 — Project, Compilation & Static Analysis

| Command | Synopsis & Key Flags | Purpose & Output |
| :--- | :--- | :--- |
| **`oven init`** | `oven init <name> [--template protocol\|cipher\|pqc\|zkp]` | Scaffolds `ProofOven.kitchen` (`.kitchen` manifest in TOML syntax), starter `.oven` spec, `lean/` bridge manifest, and `.gitignore`. |
| **`oven compile`** | `oven compile <file.oven> [--level L0\|L1\|L2\|L3] [--emit ir\|rust\|lean\|all] [--out <dir>] [--verify-aeneas] [--release]` | Compiles `.oven` through lexer/CST → dependent-lite, linear-quantum, graded-cost & constant-time checker → canonical BLAKE3-hashed 3-layer `TypedIR` (`BitWordIR`, `AlgLatQIR`, `ProtoIR`). Emits requested artifacts:<br>• `--emit ir`: canonical `.ovenir` bundle + layer/effect/cost summary card.<br>• `--emit rust`: Aeneas-clean pure Rust crate (`no_std`, zero `unsafe`); `--verify-aeneas` chains `Charon` → `Aeneas` → Lean 4.<br>• `--emit lean`: standalone Lean 4 `StatePkg` / `BitWordSem` / `VCVio` module. |
| **`oven check`** | `oven check <file.oven> [--level L0..L3] [--watch]` | Ultra-fast incremental (`salsa`, `< 50 ms`) syntax, type, linearity, constant-time, cost-grade, and Model Adequacy Gate check without running solvers or codegen. `--watch` re-checks live on file save. |
| **`oven fmt`** | `oven fmt [<paths...>] [--check]` | Lossless CST formatter preserving comments, ASCII/Unicode style preferences, and alignment. |
| **`oven lint`** | `oven lint <file.oven> [--deny-warnings]` | Crypto-specific static lints: domain-separation reuse, missing subgroup checks, non-constant-time secret branches, unconsumed linear values, draft `sketch_op` markers. |

### 3.2 Group 2 — Baking (Flagship Security Prover, Adequacy, Falsification & Bit-Security)

| Command | Synopsis & Key Flags | Purpose & Output |
| :--- | :--- | :--- |
| **`oven bake`** | `oven bake <file.oven> [--level L1\|L2\|L3] [--scenario <id\|all>] [--target-bits <N>] [--metric br-fixed\|mw-workfactor] [--quantum] [--maxdepth <exp>] [--falsify-budget <sec>] [--no-falsify] [--hints <file.pohint>] [--export-lean <dir>] [--strict] [--watch] [--tui]` | Runs the complete 5-stage security baking pipeline (Section 4) and renders the rich Verdict Card (`BAKED` / `PROOFED` / `PAR-BAKED` / `UNDERBAKED` / `BURNT (WEAK)` / `BURNT` / `RAW`) with full reduction autopsy, assumption mismatch traces, attack witnesses, concrete bit-security breakdown (explicitly reporting `br-fixed` vs. `mw-workfactor`), and crypto repair recipes. |

### 3.3 Group 3 — Execution, Simulation & Interactive Debugging (Module 03)

| Command | Synopsis & Key Flags | Purpose & Output |
| :--- | :--- | :--- |
| **`oven eval`** | `oven eval <file.oven> '<expr>' [--using <name=impl>] [--seed <hex>] [--format rich\|plain\|json]` | Direct one-liner evaluation of any `.oven` function, arrow closure, or protocol (ciphers, hashes, OT, MPC, garbled circuits, obfuscation, `zk_tx`) on concrete (`=`), random (`<-$`), or generator-produced inputs—with optional concrete-vs-stub swaps (`--using H=SHA256 \| IdealRO`) and no `scenario` wrapper required. |
| **`oven repl`** | `oven repl [<file.oven>...]` | Interactive `.oven` playground (Cryptol/Python-style REPL over `proofoven-eval`): bind values & arrow functions (`f = (x) => ...`), sample random keys (`k <-$ uniform(...)`), call functions & protocols interactively, print/log `.views`, and run `:bigo` / `:time` / `:trace` / `:bake` on the fly. |
| **`oven roast`** | `oven roast <file.oven> [--scenario <name\|file.scenario.oven>] [--input <Party.port=val>] [--gen <fn>] [--using <name=impl>] [--inputs <file.json>] [--random-inputs] [--seed <hex>] [--device auto\|cpu\|gpu] [--redact-secrets] [--save-trace <path>]` | Deterministic execution of standalone `.oven` scripts, functions, or multi-party protocols supporting exact values (`=`), seeded random sampling (`<-$` / `--random-inputs`), algorithmic input generators (`<- gen(r)` / `--gen`), concrete-vs-stub swaps, inline `print`/`log`/`assert`, and coin-tape pinning—displaying rich side-by-side `PartyView` tables (inputs, outputs, random coins, nonces, sent/received messages, RO transcript, state deltas, verification events, and cost metrics). |
| **`oven sweep`** | `oven sweep <file.oven> --runs <N> [--grid <param=a..b>] [--input <Party.port=val>] [--gen <fn>] [--random-inputs] [--seed <hex>] [--threads <N>] [--out <file.parquet>]` | Parallel Rayon + `pulp` SIMD Monte Carlo & parameter-grid sweep over exact, randomly sampled, or algorithmically generated inputs with live multi-bar progress, throughput (`trials/s`), Welford mean/variance, Wilson confidence intervals, and inline terminal sparklines. |
| **`oven trace`** | `oven trace <file.oven \| trace.oventrace.*> [--tui] [--dap-stdio] [--into-primitives] [--breakpoint <spec>] [--break-on abort\|oracle:<H>\|nonce_reuse\|round:<r>]` | Interactive terminal time-travel debugger (`step_into` down to S-box/gate/NTT, `step_over`, `step_out`, `step_back`, `jump_to`, `fork_from`, side-by-side per-party views, crypto-event breakpoints on `abort`/`oracle`/`nonce_reuse`/`round`). `--into-primitives` *(Phase 4)* opts into step-by-step subcomponent tracing inside built-in stdlib primitives (SHA-256 padded blocks / `W[0..64]` / `(a..h)` rounds, AES SubBytes/ShiftRows/MixColumns, ChaCha20, SHA-3, NTT) without slowing down normal `roast`/`sweep`/`bench`. `--dap-stdio` exposes `proofoven-dap` for editor integration. |

### 3.4 Group 4 — Dedicated Cryptanalysis & Complexity Estimation (Modules 04 & 05)

| Command | Synopsis & Key Flags | Purpose & Output |
| :--- | :--- | :--- |
| **`oven attack`** *(alias: **`oven burn`**)* | `oven attack <file.oven \| target.json> [--pillar nt\|sym\|proto\|zk\|ros\|bv\|all] [--target <symbol>] [--from-trace <run.oventrace.jsonl>] [--param <k=v>...] [--attack <name>] [--plugin <id>] [--budget <sec>] [--certify-lrat] [--tui]` | Two-mode adversarial cryptanalysis & parameter auditing: **Mode A** spec/structural auditing (built-in Pillars 1–3 + ZK/ROS + user `.oven` `detector`/`attack_model` & plugin `AttackStrategy` extensions) and **Mode B** *(Phase 3.5)* targeted concrete parameter/trace auditing via `--target`, `--from-trace`, `--param`, or `target.json`. Emits independently re-verified witnesses (`🔥 BURNT`, `reexecuted_verified: true`), Lean 4 LRAT `MinTrailActiveSBoxes` bounds, or a strict **Epistemic Horizon Receipt** (`NO ATTACK FOUND WITHIN MODEL`, listing searched horizon & unmodeled attack classes — never `"Secure"`). |
| **`oven estimate`** | `oven estimate <file.oven> [--target-bits 128\|192\|256] [--metric br-fixed\|mw-workfactor] [--quantum] [--synthesize-params] [--plot]` | Standalone concrete classical/quantum break-cost & tightness calculator (`lattice-estimator`, `CryptographicEstimators`, GNFS, Pollard-$\rho$, Cheon, Grover/BHT/Shor) inverting the exact `BoundAST` under the selected metric. `--plot` renders terminal Braille bit-security curves highlighting the bottleneck assumption; `--synthesize-params` outputs minimum parameter tables for 128/192/256-bit security. |
| **`oven bigo`** *(alias: **`oven complexity`**)* | `oven bigo <file.oven> [--target <fn\|protocol>] [--axes all\|time\|depth\|comm\|rounds\|queries\|space\|qubits] [--empirical] [--sweep <n=8..256>] [--latex]` | **Algorithmic Big-$O$ / $\Theta$ / $\Omega$ Complexity Analyzer:** statically infers and simplifies multi-axis asymptotic complexity from `TypedIR` (loops, recurrences, Master Theorem, per-op counts like group exps/field muls/pairings/hashes). `--empirical` runs deterministic op-count sweeps via `proofoven-eval`, fits observed scaling, and flags **`W_BIGO_MISMATCH`** if declared `@ Cost { ... }` annotations disagree; `--latex` emits zero-drift complexity tables. |

### 3.5 Group 5 — Cooking Outputs: Visual LaTeX, Standalone CLI Executables & Codegen (`oven cook`)

| Command | Synopsis & Key Flags | Purpose & Output |
| :--- | :--- | :--- |
| **`oven cook`** | `oven cook <file.oven> --to <latex\|bin\|rust\|lean> [--entry <fn\|protocol>] [--out <path>] [--style cryptocode\|algorithm2e\|algpseudocode\|tikz] [--bib] [--overlay-trace <trace>] [--check] [--strict-camera-ready] [--certify] [--verify-aeneas] [--release]` | **Unified artifact & output builder** pairing with `oven bake` (`bake` = prove security; `cook` = produce a usable deliverable):<br>• **`--to latex`** *(Phase 1)*: Zero-drift Overleaf-ready `.tex` visual protocol (`cryptocode`, `algorithm2e`, TikZ sequence/dataflow diagrams), PGFPlots/SVG from `plot(...)`, and Lean-synchronized bound tables with BLAKE3 provenance headers (`--bib` emits matching `oven_refs.bib` from stdlib citations; `--check` CI drift gate; `--strict-camera-ready` rejects `\PODraft`/`\POUnverified`).<br>• **`--to bin`** *(Phase 2)*: Compiles any `.oven` function, cipher, `zk_tx`, or protocol (`--entry <name>`) into a **standalone native CLI executable** that reads inputs from CLI flags, stdin, or JSON and prints outputs / party views to stdout.<br>• **`--to lean`** *(Phase 2)*: Standalone Lean 4 `StatePkg` / `BitWordSem` / `VCVio` module.<br>• **`--to rust`** *(Phase 2.5 / 5)*: **Tier 0** `--certify` (direct safe Rust + Lean 4 translation validation for ProofOven-generated code); **Tier 2** `@pack/verify-rust` `--verify-aeneas` (`Charon` → `Aeneas` → Lean 4 for auditing external/hand-written Rust crates). |
| **`oven latex`** | `oven latex <file.oven> [--style ...] [--overlay-trace <trace>] [--out <dir>] [--check] [--strict-camera-ready]` | Ergonomic shortcut alias for `oven cook <file.oven> --to latex`. |

### 3.6 Group 6 — Verification Suites, Toolchain Ops & Studio Bridge (Modules 06, 07 & 08)

| Command | Synopsis & Key Flags | Purpose & Output |
| :--- | :--- | :--- |
| **`oven test`** | `oven test [<file.oven>] [--tier pr\|nightly\|weekly] [--filter <glob>] [--seed <hex>] [--junit <path>]` | Runs inline `.oven` `test` & `property` blocks (with automatic counterexample shrinking), KATs (NIST/RFC/Wycheproof), differential checks, CST/LaTeX round-trip checks, and the 61+ case Tri-Spectrum Broken/Weak/Strong suite. |
| **`oven diff`** | `oven diff <v1.oven> <v2.oven> [--format rich\|json]` | *(Phase 3)* Semantic cryptographic diff between two protocol/primitive drafts: highlights added/removed assumptions, bit-security deltas, Big-$O$ shifts, and changed game-hop bounds. |
| **`oven kernel`** | `oven kernel [--install-jupyter \| <file.oven.md>]` | *(Phase 4)* Thin Jupyter kernel over `oven repl` and literate `.oven.md` notebook runner combining prose, runnable cells, histograms, plots, and live `oven bake` badges. |
| **`oven mutate`** | `oven mutate --suite soundness [--require-kill-rate 100]` | Executes the 14 mandatory soundness mutation operators (`MUT-*`) and prints a rich mutant kill matrix. |
| **`oven audit-axioms`** | `oven audit-axioms [--lean-root lean/] [--strict]` | Verifies `#print axioms` hygiene and the 1-to-1 bijection between `proofoven-rewrite` rules and `RewriteSoundness.lean`. |
| **`oven bench`** | `oven bench [<file.oven>] [--workloads <list\|all>] [--compare <tools>] [--out <json>]` | Runs **in-code `bench` blocks** (`time(...)` local device wall-clock ns/op, p50/p95, throughput + `bigo(...)` static & empirical Big-$O$ checks, Phase 1), or (`--workloads`, Phase 4) the reproducible Nix/Docker cross-tool benchmark harness comparing ProofOven against peer tools. |
| **`oven exotic-scorecard`** | `oven exotic-scorecard [--min-avg 16.5] [--out <md>]` | Evaluates the 24-protocol exotic completeness suite and renders the 5-axis (0–20) scorecard. |
| **`oven verify-artifact`** | `oven verify-artifact <bundle-or-dir> [--badge-out <svg>]` | *(Phase 5)* Conference artifact reviewer command: reproduces compilation, L3 Lean certs, KATs, and LaTeX provenance hashes, issuing a signed verification summary. |
| **`oven lsp`** | `oven lsp [--stdio]` | *(Phase 1–2)* Lightweight `tower-lsp` language server over `salsa`: live `RAW`/`UNDERBAKED` squiggles, inferred `EffectRow`/`CostGrade` hover, inline `Bake Theorem` CodeLens, and **opt-in visual math prettification** (displays keyboard-typed ASCII like `xor`, `<-$`, `->`, `lambda`, `delta` as `⊕`, `←$`, `→`, `λ`, `δ` on screen without mutating `.oven` files on disk) for VS Code, Neovim, and Zed. |
| **`oven pantry`** | `oven pantry install\|i <pkg\|@pack/*>` · `remove\|rm <pkg\|@pack/*>` · `list\|ls` · `update\|up [pkg]` · `search <query>` · `audit` · `vendor` · `publish [--check-semver]` | Unified package, dependency & optional Tier-2 pack manager: downloads prebuilt `ProofOven.Kernel` `.olean` tarballs (`@pack/lean`), optional isolated IPC packs (`@pack/smt`, `@pack/verify-rust`, `@pack/groebner`, `@pack/sieving`, `@pack/lean`), runs security-advisory auditing (`audit`), air-gapped vendoring (`vendor`), and federated `SecSemVer` publishing (`publish`). |
| **`oven doctor`** | `oven doctor [--json]` | Probes Rust/Lean 4 toolchains, precompiled `.olean` cache, GPU adapters (`wgpu` Metal/Vulkan/DX12 & optional CUDA), bundled permissive solvers (`CaDiCaL`/`HiGHS`), pure-Rust engines (`proofoven-solver`/`proofoven-estimators`/`proofoven-lattice`), optional Tier-2 `@pack/*` IPC packs, license isolation status, and L2 BLAKE3 cache health. |
| **`oven workers`** | `oven workers status\|warmup\|recycle\|clean-cache` | Inspects and manages persistent warm solver pools (`Lean 4` LSP, optional `@pack/smt` `Z3`/`cvc5`/`Bitwuzla`) and the content-addressed disk cache. |
| **`oven studio`** | `oven studio [<file.oven>]` | *(Phase 4 / V2.0)* Opens the project or focused file in the Tauri 2 ProofOven Visual Studio GUI. |
| **`oven completions`** | `oven completions bash\|zsh\|fish\|powershell` | Generates shell tab-completions via `clap_complete`. |

### 3.7 Global Flags (Available on Every Command)
- `--format rich|plain|json|sarif` (defaults to `rich` on interactive TTY, `plain` when piped)
- `--color auto|always|never` (strictly honors `NO_COLOR` and `CLICOLOR_FORCE`)
- `--quiet` / `-q` and `--verbose` / `-v` (`-vv` enables structured `tracing` solver telemetry)
- `--cache-dir <path>` / `--no-cache` (controls L2 BLAKE3 disk cache)
- `--threads <N>` / `--timeout <secs>` (hard resource and wall-clock caps passed into `ExecContext`)
- `--device auto|cpu|gpu` *(Phase 3–5, execution/sweep/bench/attack/cook commands)*: selects execution backend for the whole program (or overrides per-subroutine `@device(...)` hints), cleanly falling back to CPU `rayon` + `pulp` with `W_GPU_FALLBACK_CPU` when hardware is absent or code is sequential/stateful.

---

## 4. Deep Dive: The `oven bake` Pipeline & Burnt Forensics Engine

When a user runs `oven bake protocol.oven`, `proofoven-cli` drives a deterministic 5-stage pipeline over `proofoven-gui-core` with live terminal progress updates, structured cancellation (`Ctrl-C` cleanly terminates child solver workers via `CancellationToken`), and rich forensic reporting.

```mermaid
flowchart LR
    S0["Stage 1: Pre-Heat\nCompile + Type/Linearity +\nModel Adequacy Gate (1–4)"] -->|"Compile Error"| RAW["✗ RAW (Exit 1)"]
    S0 -->|"Adequacy Defect"| UNDER["◔ UNDERBAKED (Exit 3)\n+ Missing Ingredient Recipe"]
    S0 -->|"Adequate + Scenario Matrix"| S1["Stage 2: Taste Test\nFast Bounded Falsifier\n(BMC/SMT, ReductionFalsifier, Sym)"]
    S1 -->|"Re-Executed Attack /\nBroken Reduction"| BURNT["🔥 BURNT (Exit 5)\n+ Hop Autopsy & Witness"]
    S1 -->|"No Fast Attack"| S2["Stage 3: Bake\nDeterministic Prover\n(egg E-Graph, Assump Match,\nδ-Hybrid, CEGIS Sim)"]
    S2 -->|"Hop Fails / Secret Escapes /\nAssump Mismatch"| BURNT
    S2 -->|"Open admit_hop (L2)"| PAR["◐ PAR-BAKED (Exit 0/2)"]
    S2 -->|"Budget Exhausted"| UNDER
    S2 -->|"Full Certificate"| S3["Stage 4: Temp Check\nLean 4 Kernel Cert +\n#print axioms Audit"]
    S3 -->|"Kernel Reject / Axiom Fail"| BURNT
    S3 -->|"Verified BoundAST"| S4["Stage 5: Bit-Security Probe\nConcrete Complexity &\nTightness Estimators"]
    S4 -->|"IT or λ_prov ≥ Target"| BAKED["✓ BAKED (Exit 0)\nCertified Security Dossier"]
    S4 -->|"λ_prov < Target or\nTightness Collapse"| WEAK["⚠ BURNT (WEAK) (Exit 4)\n+ Bottleneck & Param Fix"]
```

### 4.1 What the "Burnt Forensics" Report Explains (Broken vs. Weak)

To make debugging cryptographic proofs feel as clear as `rustc`'s borrow checker, every `BURNT` or `UNDERBAKED` verdict populates a structured `ForensicDiagnosis` object rendered in the terminal (and serialized identically in `--format json|sarif`):

1. **Failure Classification & Exact Source Span:** Pinpoints the `.oven` lines using `miette`/`ariadne` multi-file span underlines (e.g., protocol handler line vs. assumption declaration line vs. hybrid hop line).
2. **Game-Hop Chain & Failing Transition:** Renders the proof sequence inline (`H₀ (Real) ──✓──► H₁ ──✗──► H₂ ... H_δ (Ideal)`) so the user sees immediately *which* hop succeeded, *which* hop burned, and *which* downstream hops were skipped.
3. **Assumption & Reduction Mismatch Diagnosis** (structured `BurnCause` variants):
   - **`AssumptionCapabilityGap`:** Required capability (e.g., `KnowledgeSoundness.Extract`, `ProgROM`, `StraightLineExtract`, `IND-CCA2`) is missing from the declared primitive assumption (e.g., only `Soundness`, `NonProgrammableROM`, or `IND-CPA`).
   - **`ReductionSecretEscape`:** Pattern-directed assumption matching (`L_A → R_A`) failed because a secret variable inside `L_A` escapes into the reduction context `R` (shows exact variable, allocation site, and escaping use site!).
   - **`ReductionBoundFalsified`:** `ReductionFalsifier` found a finite-domain adversary `A*` and input distribution whose exact rational advantage strictly exceeds the claimed hop bound (e.g., `Adv = 1/4 = 0.25 > claimed negl(λ)` in a flawed reactive `PSI-CA` reduction).
   - **`ConcreteAttackWitness`:** Pillar 1/2/3 cryptanalysis synthesized and **re-executed** a concrete break (key recovery, forgery, replay trace, Frozen Heart, nonce reuse, HNP lattice vector, differential trail) against `proofoven-eval`.
   - **`OracleModelViolation`:** Classical-only oracle trick (e.g., `RO.query_list` inspection or non-separated domain tags) invoked under `QROM` or `STD` threat model.
   - **`AdequacyCollapse`:** Model Adequacy Gate caught stateful single-round collapse, protocol-to-experiment BLAKE3 drift, or simulator honest-state taint leak (`UNDERBAKED`).
   - **`WeakBitSecurityOrTightnessCollapse`:** Theorem verified, but classical or quantum $\lambda_{\text{prov}}$ falls below `--target-bits` due to an under-sized parameter or a non-tight reduction edge (`BURNT (WEAK)`), explicitly attributing lost bits per hop ($\log_2 L_k$, $\alpha_k = 1/2$ root loss, $\Delta t_k$ overhead) and naming the bottleneck assumption.
4. **Reproducible Witness & Drill-Down Hook:** When a concrete trace or witness exists, prints a compact visual attack flow, confirms `[RE-EXECUTED & VERIFIED]`, saves the artifact to `.proofoven/artifacts/<hash>.oventrace.jsonl`, and prints the exact one-line command to step through it (`oven trace .proofoven/artifacts/... --tui`).
5. **Actionable Crypto Repair Recipe:** Proposes concrete, domain-accurate fixes (e.g., *"1. Upgrade `Ψ_L` from `Soundness` to `KnowledgeSoundness`; 2. Insert `verify zkpVfy(vk, stmt, π) else abort` before line 84; 3. Or bump `MLWE` rank `k: 2 → 3` to reach 134.2 quantum bits"*).

---

## 5. Rich Visual Output Specifications (Terminal Mockups)

### 5.1 `oven compile` — Rich Compilation & IR Card

```text
╭─ ProofOven Compile ────────────────────────────────────────── [L3 · 38ms] ─╮
│ Source   protocols/psi_ca.oven     (BLAKE3: e4f19a7c2b03d8e5)              │
│ Status   ✓ COMPILED (0 errors, 0 warnings)                                 │
├────────────────────────────────────────────────────────────────────────────┤
│ Stratified Typed IR Summary                                                │
│  • BitWordIR :  0 tables,  2 helper fns  (constant-time: ✓ clean)          │
│  • AlgLatQIR :  2 algebras (Ristretto255, Zq<p>),  9 fns (linear-Q: n/a)   │
│  • ProtoIR   :  1 functionality (F_PSI_CA), 1 protocol (PSI_CA), 2 roles   │
│  • Effects   :  Prob, State<Set>, Oracle<RO, ProgROM>, Net<AuthChan>, Abort│
│  • Cost Grade:  rounds = δ,  RO_queries = O(δ·|X|),  group_exps = O(δ·|X|) │
├────────────────────────────────────────────────────────────────────────────┤
│ Emitted Artifacts                                                          │
│  → target/oven/psi_ca.ovenir             (42.8 KiB, canonical IR)          │
│  → target/oven/lean/PSI_CA.lean          (18.4 KiB, StatePkg module)       │
╰────────────────────────────────────────────────────────────────────────────╯
```

### 5.2 `oven bake` — `✓ BAKED` (Certified Secure)

```text
╭─ ProofOven Bake ────────────────────────────────────────── ✓ BAKED [4.82s] ╮
│ Target    PSI_CA realizes F_PSI_CA      Level: L3 (Certified)              │
│ Threat    Malicious(Client) × SemiHonest(Server) · Static · δ-Round · ROM  │
│ Digest    IR e4f19a7c · Lean Kernel v4.16 · Axioms: [propext, choice, quot]│
├────────────────────────────────────────────────────────────────────────────┤
│ Scenario Matrix (3 cells)                                                  │
│  ✓ [S1] Honest × Honest          Correctness (Exact)            0.12s      │
│  ✓ [S2] SemiHonest × SemiHonest  Subsumed by S3 (Dominated)     —          │
│  ✓ [S3] Malicious(C) × SH(S)     Reactive Sim (Lean 4 ✓)        4.41s      │
├────────────────────────────────────────────────────────────────────────────┤
│ Certified Game-Hop Chain [S3]                                              │
│  Real(Π) ─[egg:lazy-RO]→ H₁ ─[extract:Ψ_L]→ H₂ ─[δ-hyb:DDH]→ Ideal(F∘Sim) │
│   Bound: Adv(A) ≤ δ·Adv_DDH(t + t_R) + Adv_KS(Ψ_L) + (q_H² + δ²)/2^256     │
├────────────────────────────────────────────────────────────────────────────┤
│ Concrete Bit-Security (Target: 128-bit Classical · δ=1024, q_H=2^40)       │
│  Assumption    Direct Bits   Loss     Provable Bits   Estimator            │
│  DDH (Rist255)   126.4 b    -10.0 b      116.4 b*     Pollard-ρ            │
│  Ψ_L (Σ-Bullet)  126.4 b     -0.0 b      126.4 b      Pollard-ρ            │
│  Stat (RO/Coll)  176.0 b     -0.0 b      176.0 b      Birthday             │
│  Overall Provable: 128.1 b (curve: P-384) · Tightness Gap: 10.0 b (δ-hyb)  │
│  Bottleneck: DDH via δ-round hybrid hop H₂ → Ideal                         │
├────────────────────────────────────────────────────────────────────────────┤
│ Fine-Print Receipt: Gate 5 Non-Vacuity ✓ · Metric: br-fixed · TCB: Lean 4  │
╰────────────────────────────────────────────────────────────────────────────╯
```

### 5.3 `oven bake` — `🔥 BURNT` (Broken Reduction & Missing Check)

```text
╭─ ProofOven Bake ────────────────────────────────────────── 🔥 BURNT [0.94s] ╮
│ Target    PSI_CA_Draft realizes F_PSI_CA     Level: L2 → ABORTED           │
│ Verdict   BURNT (2 fatal defects: 1 attack witness, 1 broken reduction)    │
├────────────────────────────────────────────────────────────────────────────┤
│ Game-Hop Autopsy [S3: Malicious(Client) × SemiHonest(Server)]              │
│  Real(Π) ──✓ [lazy-RO]──► H₁ ──✗ BURNT [extract:Ψ_L]──► H₂ ··· Ideal       │
├────────────────────────────────────────────────────────────────────────────┤
│ Defect #1 [E_PROOF_SIM_FAIL / W_MISSING_ZKP_VFY] — Concrete Attack Found   │
│   ╭─[protocols/psi_ca_draft.oven:82:13]                                    │
│ 81│   Server: {                                                            │
│ 82│       T_t <- [ a^{k_s} | a in A_t ];                                   │
│   │       ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^ untrusted A_t processed without    │
│   │                                     dominating zkpVfy(vk, A_t, π_t)    │
│   ╰─                                                                       │
│   Re-Executed Attack Witness [VERIFIED via proofoven-eval, seed=0x50524f]: │
│    Round 2: Client* ──(A_2 = [g^0, ...], π_2 = ⊥)──► Server [ACCEPTED!]    │
│    Effect : Malicious Client learns server set element membership outside  │
│             ideal leakage F_PSI_CA.leakage(|X ∩ Y|).                       │
│    Replay : oven trace .proofoven/artifacts/wit_9a3f.oventrace.jsonl --tui │
├────────────────────────────────────────────────────────────────────────────┤
│ Defect #2 [E_REDUCTION_FALSIFIED] — Assumption Does Not Follow Reduction   │
│   Hop H₁ → H₂ (Prop. A.2): Claimed |Pr[H₁] - Pr[H₂]| ≤ Adv_DDH + negl(λ)  │
│   Why it failed:                                                           │
│    • Capability mismatch: Sim_C calls Extract(r) at line 118, but declared │
│      assumption `Ψ_L` only provides `Soundness` (missing `KnowledgeSound`).│
│    • Finite-domain falsifier (|U|=4): concrete adversary A* guesses bit    │
│      with exact advantage 1/4 (0.25) > claimed bound 0.00 (unconditioned   │
│      event in round-transition hybrid).                                    │
├────────────────────────────────────────────────────────────────────────────┤
│ Repair Recipe                                                              │
│  1. Add `verify ZKP.VerifyExp(g, A_t, pi_t) else abort` before line 82.    │
│  2. Upgrade assumption `Ψ_L` from `Soundness` → `KnowledgeSoundness`.      │
│  3. Condition hybrid transition H₁→H₂ on non-collision event `E_fresh`.    │
╰────────────────────────────────────────────────────────────────────────────╯
```

### 5.4 `oven bake` — `⚠ BURNT (WEAK)` (Below Bit-Security Threshold / Tightness Collapse)

```text
╭─ ProofOven Bake ─────────────────────────────────── ⚠ BURNT (WEAK) [6.15s] ╮
│ Target    ToyMLKEM_FO (n=256, k=2, q=3329, η=2)  Target: 128-bit Quantum   │
│ Verdict   Lean 4 Proof ✓ Verified, but concrete security is BELOW TARGET   │
├────────────────────────────────────────────────────────────────────────────┤
│ Concrete Bit-Security Breakdown (QROM · MAXDEPTH=2^64, q_H=2^64)           │
│  Component       Direct(C/Q)   Reduction Loss   Provable(C/Q)  Status      │
│  MLWE(k=2,η=2)   118.2 / 107.4   -0.0 b          118.2 / 107.4  ✗ < 128 b  │
│  FO-O2H (SC)       —           -21.0 b (√q_H)     97.2 /  86.4  ✗ < 128 b  │
│  Bottleneck      MLWE Core-SVP (Quantum 2^{0.265β}) + Semi-Classical O2H   │
│  Tightness Gap   21.0 bits lost at hop H₂ → H₃ (QROM SC-O2H root loss)     │
├────────────────────────────────────────────────────────────────────────────┤
│ Recommended Parameter Fix (`oven estimate --synthesize-params`)            │
│  • Bump module rank `k: 2 → 3` (ML-KEM-768) for 164.1 Q-bits direct        │
│    (or `k: 4` for ≥ 128 Q-bits *provable* under SC-O2H loss).              │
╰────────────────────────────────────────────────────────────────────────────╯
```

### 5.5 Unified Rich Output, Finding Deduplication & Structured Cards Across All Tools *(Phase 3.5)*

No `oven` subcommand, REPL `:command`, or `/playground` panel should dump raw unstyled walls of text (`attack_summary()`-style plain prose). Every tool shares a cohesive visual design language (`render/theme.rs` + structured JSON payloads):

1. **Shared Terminal Design System (All `oven` Commands + `oven repl`):**
   - Rounded Unicode cards (`╭─ ... ─╮`), dim metadata headers, semantic status pills (`✓ BAKED` green, `⚠ WEAK` amber, `🔥 BURNT` crimson, `◔ UNDERBAKED` yellow, `✗ RAW` red), aligned key-value fact rows, and syntax-highlighted snippets/witnesses via `owo-colors` + `comfy-table` + `miette`/`ariadne`.
   - Strict `NO_COLOR`, `--no-color`, `--format plain`, and non-TTY pipe compliance (automatically degrading Unicode boxes & ANSI escapes cleanly for scripts/CI while keeping `--format json|sarif` byte-stable).
   - Consistent polish across every subcommand: `compile`, `check`, `lint`, `bake`, `attack` (`burn`), `repl` (`:attack`, `:bake`, `:bigo`, `:trace`, `:time`), `roast`, `eval`, `sweep`, `trace`, `estimate`, `bigo`, `diff`, `cook`, `test`, `mutate`, `audit-axioms`, `pantry`, `doctor`, and `workers`.
2. **Cryptanalysis Finding Deduplication & Grouped Repairs (`oven attack` / `:attack`):**
   - Replace raw plain-text `attack_summary()` dumps in both CLI and REPL with structured per-witness cards (Target, Attack Class + Code, Verified badge, Recovered Secret & Advantage, indented collapsible/numbered trace steps).
   - Group identical repair advice when multiple functions trigger the same vulnerability class (e.g., `shift_char`, `caesar_enc`, `caesar_dec` sharing one `BRK-19` repair box), and suppress noisy inverse/helper duplicates (such as `caesar_dec` reporting `k=0` alongside `caesar_enc`).
3. **Structured Web `/playground` Witness & Report Cards (`website/`):**
   - Render structured JSON returned by `proofoven-wasm` (`res.witnesses`, `res.horizon`, `res.diagnostics`, `res.views`) as interactive UI cards instead of dumping `res.summary` into a `<pre>`:
     - **Card header:** target symbol, attack class (`BRK-19 · KeyRecovery`), and `Verified` / `Heuristic` badge (`reexecuted_verified`).
     - **Key facts row:** recovered secret, advantage, and diagnostic code (`E_CA_ATTACK_VERIFIED`).
     - **Collapsible attack trace steps** and a concise **Suggested fix** box (plus a compact Epistemic Horizon footer when 0 findings are detected).

---

## 6. Interactive Terminal Workbench (`--tui` Mode)

Passing `--tui` to `oven bake`, `oven trace`, or `oven attack` launches a responsive, keyboard-first **`ratatui`** terminal application (providing visual exploration in Phases 1–3, long before the Tauri 2 desktop GUI ships in Phase 4):

- **Baking TUI (`oven bake --tui`):**
  - Left pane: Scenario Matrix + navigable Game-Hop DAG (green/amber/crimson nodes).
  - Top-right pane: Structural side-by-side diff of the selected game hop (`H_i` vs `H_{i+1}`) with rewrite rule, assumption, and Lean certificate line—or highlighted `BURNT` assumption mismatch.
  - Bottom-right pane: Concrete Bit-Security table, Braille complexity curve, and Repair Recipe.
- **Time-Travel Trace TUI (`oven trace --tui`):**
  - Top bar: Timeline scrubber `t = 0 .. T` with round markers and breakpoint indicators.
  - Left pane: Collapsible hierarchical execution tree (`Round → Party → Subcomponent → S-Box / NTT / Oracle`).
  - Right panes: Side-by-side live `PartyView` inspectors (`Inputs`, `Coins`, `Nonces`, `Transcript`, `RO Table`, `State Diff`), with `i`/`o`/`u`/`b` keys for `step_into`, `step_over`, `step_out`, `step_back`, and `f` for `fork_from`.
- **Cryptanalysis TUI (`oven attack --tui`):**
  - Live solver portfolio progress (MILP/SAT/SMT/flatter/msolve), Unicode 24-bit color-block **Active S-Box Heatmap** (rounds × byte/word lanes), and verified `AttackWitness` inspector.

---

## 7. Rust Crate Design & Dependencies (`crates/proofoven-cli`)

All CLI dependencies strictly satisfy ProofOven's **Green License Tier** (permissive SPDX allowlist) enforced by `cargo deny`:

| Dependency | License | Role in `proofoven-cli` |
| :--- | :--- | :--- |
| **`clap` (v4) + `clap_complete`** | MIT OR Apache-2.0 | Declarative subcommands, help formatting, shell completions |
| **`miette` + `ariadne`** | Apache-2.0 / MIT | Multi-span annotated `.oven` error & Burnt Forensics source rendering |
| **`ratatui` + `crossterm`** | MIT | Full-screen interactive `--tui` mode (proof DAG, trace debugger, heatmaps, Braille plots) |
| **`indicatif` + `console`** | MIT | Live multi-stage oven baking spinners, Rayon sweep progress bars, TTY/color detection |
| **`owo-colors`** | MIT | Zero-allocation TrueColor / ANSI styling with `NO_COLOR` compliance |
| **`comfy-table`** | MIT | Responsive Unicode box-drawing cards and alignment-safe tables |
| **`serde_json` / `serde-sarif`** | MIT OR Apache-2.0 | Stable `--format json` and `--format sarif` CI reports |

### Internal Module Layout (`crates/proofoven-cli/src/`)
```text
crates/proofoven-cli/src/
├── main.rs               # Entrypoint, clap dispatch, global format/color/cancellation setup
├── commands/
│   ├── init.rs           # oven init
│   ├── compile.rs        # oven compile, check, fmt, lint
│   ├── bake.rs           # oven bake (5-stage pipeline orchestrator)
│   ├── exec.rs           # oven roast, eval, repl, sweep, trace
│   ├── cryptanalysis.rs  # oven attack (burn), estimate
│   ├── latex.rs          # oven latex
│   ├── verify.rs         # oven test, mutate, audit-axioms, bench, exotic-scorecard, verify-artifact
│   └── ops.rs            # oven doctor, workers, studio, completions
├── verdict.rs            # OvenVerdict enum (Baked/ParBaked/Underbaked/BurntWeak/Burnt/Raw) & exit codes
├── render/
│   ├── theme.rs          # TrueColor/256-color/NO_COLOR palettes & terminal capability detection
│   ├── forensics.rs      # Burnt Forensics renderer (hop chain, assumption autopsy, witness, repair recipe)
│   ├── tables.rs         # Scenario matrix, PartyView, bit-security & parameter synthesis tables
│   ├── plots.rs          # Braille bit-security curves, sparklines, color-block active S-box heatmaps
│   └── sarif.rs          # JSON & SARIF v2.1 serializers
└── tui/
    ├── app.rs            # Shared ratatui event loop & CancellationToken bridge
    ├── bake_view.rs      # Interactive Game-Hop DAG + hop diff + complexity TUI
    ├── trace_view.rs     # Interactive time-travel subcomponent & PartyView TUI
    └── attack_view.rs    # Interactive cryptanalysis portfolio & heatmap TUI
```

---

## 8. Phased CLI Delivery Timeline (Aligned with `ROADMAP.md`)

| Phase | Target Version | CLI & Rich Terminal Deliverables | Go/No-Go Verification Gate |
| :--- | :--- | :--- | :--- |
| **Phase 0** *(Months 1–2)* | V0.1 | `oven` binary (`proofoven` alias), `ProofOven.kitchen` (`.kitchen` TOML-syntax manifest) + `proofoven.lock` schema, `init`, `compile --emit ir`, `check` (`--watch`), `fmt`, `lint`, `doctor`, `pantry install @pack/lean` (precompiled kernel `.olean` bundle); `miette`/`ariadne` rich diagnostics (`RAW` & initial `UNDERBAKED`); `--format json`. | `oven compile` parses/typechecks `OTP`, `Shamir`, `ElGamal`, `Schnorr`, `PSI-CA` in `< 50 ms` with rich IR summary cards; snapshot tests pass on TTY & `NO_COLOR`. |
| **Phase 1** *(Months 3–5)* | V0.5 | **`oven roast`** (rich `PartyView` cards, standalone scripts, `print`/`log`/`assert`, `--gen`, `--using` concrete-vs-stub swap), **`oven eval`** & **`oven repl`** (direct function/closure/protocol calls on concrete, random, or generator inputs, zero boilerplate), **`oven test <file.oven>`** (inline `test` & `property` blocks w/ counterexample shrinking), `oven sweep` (multi-bar Rayon progress + CI stats), `oven trace` (CLI step-through + initial `ratatui` `--tui`), **`oven bigo`** & **`oven bench <file.oven>`** (in-code `bench` local `time(...)` timing + static/empirical Big-$O$ curve fitting), **`oven cook --to latex`** (`oven latex` alias + `--check`), thin **`oven lsp`** (`tower-lsp` diagnostics, hover & visual math prettification), and **`oven bake --level L1`** (Adequacy Gate + fast bounded falsifier emitting first **`🔥 BURNT`** forensics reports). | `oven roast`/`eval`/`repl`/`test` execute Caesar, Vigenère, Feistel & AES-128 plus standalone `std.math`/`std.bytes`/`std.dist`/`std.linalg`/`std.io` tests directly on given keys/generators with `print`/`assert`/`bench`; `oven bake` burns broken reactive `PSI-CA` drafts with annotated source spans, re-executed witness replay command, and repair hints; `oven bigo --empirical` verifies `O(δ·|X|)` scaling; `oven cook --to latex --check` & `oven lsp` green. |
| **Phase 2** *(Months 6–9)* | **V1.0** | Full **`oven bake`** (L2 `◐ PAR-BAKED`, L3 `✓ BAKED` w/ Fine-Print Threat-Model & Gate 5 Non-Vacuity Receipt, `◔ UNDERBAKED`, `⚠ BURNT (WEAK)`, `🔥 BURNT`) with full Game-Hop DAG autopsy, assumption-mismatch diagnostics, repair recipes, and **`oven bake --tui`**; **`oven cook --to bin`** (standalone native CLI executable taking stdin/flags/JSON inputs & emitting outputs) & **`--to lean`** (`oven compile --emit lean`); `zk_tx` contract-style ZKP execution; `oven estimate --metric br-fixed\|mw-workfactor` (Pollard-$\rho$/GNFS); `oven bigo` Master-Theorem recurrence solver & `--latex` tables; `oven test`, `oven mutate`, `oven audit-axioms`; `--format sarif` & shell completions; `oven lsp` inline `Bake Theorem` CodeLens. | End-to-end `✓ BAKED` Lean 4 certs on `OTP`, `Shamir`, `ElGamal`, `Schnorr`, reactive `PSI-CA` / `PSI-SUM`; `oven cook --to bin` produces working standalone CLI binaries for Caesar, AES-128 & `PSI-CA`; 100% of 14 `MUT-*` mutants emit exact expected `BURNT`/`UNDERBAKED` exit codes & diagnostics. |
| **Phase 3a–3b** *(Months 10–14)* | V1.3–V1.5 | Full **`oven attack` / `oven burn`** (Pillar 1 key/lattice recovery via pure-Rust **`proofoven-lattice`** + Pillar 2 MILP/SAT trails via bundled `HiGHS`/`CaDiCaL` with active S-box heatmaps & Lean LRAT `MinTrailActiveSBoxes` certs + pure-Rust **`proofoven-solver`** `QF_BV` + 3-tier $\text{AC}^4$ $\mathbb{F}_p$/SAT ZK under-constraint & ROS detectors + user `.oven` `detector`/`attack_model` plugins + Epistemic Horizon Receipts + `--tui`); `oven estimate --synthesize-params --plot --export-svg --export-pgfplots` (pure-Rust **`proofoven-estimators`** + Braille/SVG/PGFPlots curves); **`oven diff`** (semantic crypto diff across protocol drafts), `oven cook --to latex --bib`, `oven trace --break-on` crypto-event breakpoints; **Tier-A `pulp` SIMD + feature-gated `wgpu` GPU stdlib kernels** (`--device auto\|cpu\|gpu` & `@device(gpu)`); `oven workers` & **`oven pantry`**. | `oven bake` flags under-sized MLWE / 3DES / RSA-1024 as `⚠ BURNT (WEAK)` with exact bit-security & parameter fixes; `oven attack` recovers biased ECDSA keys via pure-Rust `proofoven-lattice`, catches `zkbugs` under-constrained circuits, and certifies AES-4r/6r LRAT bounds; `oven diff` & Tier-A `pulp`/`wgpu` kernels match CPU bit-for-bit. |
| **Phase 3.5** *(Pre-Phase 4)* | V1.6 | **Two-Mode `oven attack`, Unified Rich CLI/REPL/Playground UX & Docs Sync:** `--target <symbol>`, `--from-trace <run.oventrace.jsonl>`, repeatable `--param <k=v>`, and schema-validated `target.json` dispatching into pure-Rust `proofoven-lattice`/`proofoven-solver`/`symmetric_trails` with independent witness verification (`reexecuted_verified: true`), dynamic `EpistemicHorizonReceipt` searched bounds, new `BRK-*` diagnostics; **unified rich terminal cards & ANSI styling across all `oven` commands & `oven repl`** (eliminating plain-text walls like `attack_summary()`, adding finding deduplication & grouped repair boxes while honoring `NO_COLOR`/non-TTY pipes); structured `/playground` witness/horizon cards replacing `<pre>{res.summary}</pre>`; and updated `docs/` + `website/` showcase. | End-to-end `oven attack` concrete targets emit verified witnesses (`exit 5`), strong baselines emit `exit 0` with exact searched horizons; snapshot tests verify rich TTY + `NO_COLOR`/plain output across all `oven` subcommands & REPL with deduplicated `BRK-19` repairs; `proofoven-wasm` + `website/` builds pass cleanly with structured witness cards. |
| **Phase 4** *(Months 15–19)* | V2.0 | **`oven studio`** launcher (CLI ↔ Tauri 2 Visual Studio handoff); **`oven kernel`** (Jupyter kernel + literate `.oven.md` notebook runner); **stub/mock elimination**: wire `oven compile --emit lean` to `proofoven-lean-bridge::emit_lean_certificate` (removing `render_lean_stub`), add real SHA-256-verified `@pack/*` download/install in `oven pantry install`, and upgrade `BLS12_381`/`Poseidon2`/`SigmaBullets` from symbolic mocks to concrete implementations; **Tier-B GPU `BitWordIR` & parallel comprehension offload** (`wgpu`/WGSL compute shaders for massive `oven sweep --device gpu` & bitsliced cryptanalysis + `bench` `device = gpu`); QROM O2H & quantum `MAXDEPTH` curves in `oven bake` / `oven estimate`; **`oven bench --workloads`** reproducible Nix/Docker cross-tool benchmark runner. | Seamless CLI → Studio & Jupyter notebook handoff; zero `by trivial` stubs in `oven compile --emit lean`; `oven pantry install @pack/*` verifies SHA-256 tarballs; GPU `oven sweep --device gpu` passes bit-exact CPU differential checks at 10×+ speedup on batched ciphers; QROM FO-transform `✓ BAKED` with quantum bit-security curves; published benchmark tables from `oven bench`. |
| **Phase 5** *(Months 20–30+)* | V3.0+ | **Dual Rust verification:** **`oven cook --to rust --certify`** (Tier 0 direct Rust + Lean 4 translation validation) and **`--verify-aeneas`** (Tier 2 `@pack/verify-rust`: `Charon` → `Aeneas` → Lean 4 for external crates); **`oven exotic-scorecard`** (24-protocol rubric); **`oven pantry publish`/`audit`/`vendor`** (`SecSemVer` registry); **`oven verify-artifact`** (Conference Artifact Verification CLI/Badge). | Verified Rust codegen (Tier 0 & Tier 2); 24-protocol exotic scorecard green; zero-touch conference artifact verification badge flow. |
