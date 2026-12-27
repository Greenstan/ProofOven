# ProofOven Module 6 — Rust Runtime & External Engines Architecture Plan

> **Companion Documents:**  
> - [cli-plan.md](cli-plan.md) — Detailed specification of the rich **`oven` (`proofoven`) CLI & `ratatui` TUI workbench**, `oven compile`, `oven bake` (`BAKED` / `PAR-BAKED` / `UNDERBAKED` / `BURNT (WEAK)` / `BURNT` / `RAW`) forensics, complete command taxonomy, exit codes, and phased timeline.  
> - [web-tooling-report.md](web-tooling-report.md) — Full 49+ tool catalog, URLs, licenses, and Reuse/Wrap/Benchmark/Skip verdicts.  
> **Goal:** Deliver a blazing-fast, incremental, permissively licensed Rust core (`MIT OR Apache-2.0`) that cleanly orchestrates external SMT/SAT/MILP/CAS/lattice solvers and Lean 4 (`VCVio`) proof checking with strong process/licensing isolation and a rich daily-driver CLI/TUI experience.

---

## 1. Rust Workspace & Crate Architecture

ProofOven is organized as a single Cargo workspace (`resolver = "2"`, Rust 2021/2024 edition) split into **13 core crates** (+ optional feature-gated **`proofoven-jit`** = 14) plus a lightweight out-of-process worker protocol. Every crate boundary enforces strict layering: syntax & IR carry zero solver dependencies; GUI & CLI are thin frontends over `proofoven-gui-core` / query APIs.

### 1.1 Dependency DAG

```mermaid
flowchart TD
    SYN["proofoven-syntax<br/>(Lexer, Parser, CST/AST, Spans)"]
    IR["proofoven-ir<br/>(Typed SSA/ANF IR, Salsa DB schema, Cost/Advantage types)"]
    EVAL["proofoven-eval<br/>(SIMD/Rayon sweeps, Zero-copy trace ring buffer, Rust stdlib)"]
    REW["proofoven-rewrite<br/>(egg/egglog e-graphs, canonicalization, proof-producing rewrites)"]
    SOLVER["proofoven-solver<br/>(Pure-Rust CDCL SAT+LRAT, QF_BV, QF_UFLIA/LRA/FF)"]
    EST["proofoven-estimators<br/>(Pure-Rust lattice/MQ/SD/LPN/GNFS/Pollard-ρ estimators)"]
    LAT["proofoven-lattice<br/>(Pure-Rust L² / recursive LLL / BKZ / Babai CVP / Coppersmith)"]
    PROVER["proofoven-prover<br/>(Game-hop planner, reduction checker, advantage bounds)"]
    CA["proofoven-cryptanalysis<br/>(SAT/SMT/MILP encoders, Tier 0 lattice/Horn-MSR, Tier 2 IPC)"]
    LEAN["proofoven-lean-bridge<br/>(ProofOven.Kernel/VCVio codegen, Lean 4 IPC, verify-rust pipeline)"]
    LATEX["proofoven-latex<br/>(Paper-ready LaTeX games, pseudocode, tables, TikZ/plots)"]
    GUICORE["proofoven-gui-core<br/>(Salsa host, LSP/RPC state, streaming trace views, cancellation)"]
    CLI["proofoven-cli (`oven`)<br/>(Rich CLI & ratatui TUI: compile, roast, bake, cook, pantry, attack, CI)"]
    JIT["proofoven-jit (optional, --features jit)<br/>(Cranelift W^X leaf JIT; never active in oven bake)"]

    IR --> SYN
    EVAL --> IR
    EVAL -. "opt. --features jit" .-> JIT
    REW --> IR
    SOLVER --> IR
    EST --> IR
    LAT --> IR
    PROVER --> IR
    PROVER --> REW
    PROVER --> EST
    PROVER --> SOLVER
    CA --> IR
    CA --> EVAL
    CA --> SOLVER
    CA --> LAT
    CA --> EST
    LEAN --> IR
    LEAN --> PROVER
    LATEX --> IR
    LATEX --> PROVER
    LATEX --> CA
    GUICORE --> SYN
    GUICORE --> IR
    GUICORE --> EVAL
    GUICORE --> REW
    GUICORE --> SOLVER
    GUICORE --> EST
    GUICORE --> LAT
    GUICORE --> PROVER
    GUICORE --> CA
    GUICORE --> LEAN
    GUICORE --> LATEX
    CLI --> GUICORE
```

### 1.2 Core Crate Responsibilities & Key Crates

| Crate | Primary Responsibility | Key Dependencies | License Tier |
| :--- | :--- | :--- | :--- |
| **`proofoven-syntax`** | Lossless CST/AST parsing, error recovery, source spans (`rowan` or `chumsky` + `logos`), doc comments, formatter. | `logos`, `rowan`/`chumsky`, `ariadne` (diagnostics) | MIT / Apache-2.0 |
| **`proofoven-ir`** | Canonical typed cryptographic IR (groups, rings, fields, bitvectors, oracle games, adversaries, probability/advantage expressions, cost models). Defines core **`salsa`** input/tracked structs & interned IDs. | `salsa`, `serde`, `rkyv`/`bincode`, `bitflags`, `smol_str` | MIT / Apache-2.0 |
| **`proofoven-eval`** | Fast concrete execution, Monte Carlo distinguishing experiments, SIMD/Rayon parameter sweeps, executable stdlib (`arkworks`, `curve25519-dalek`, `p256`, `ml-kem`, `libcrux-ml-kem`), zero-copy trace ring buffer. | `rayon`, `pulp`, `rtrb`, `ark-ff`, `ark-ec`, `ark-poly`, `curve25519-dalek`, `p256`, `ml-kem`, `libcrux-ml-kem`, `crypto-bigint`, `num-bigint` *(optional: `plonky3`, `halo2`, `tfhe-rs`)* | MIT / Apache-2.0 / BSD-3 *(opt: BSD-3-Clear)* |
| **`proofoven-rewrite`** | Equality saturation & algebraic/game-hop simplification using **`egg`** (classic fast rewrites, 33 rules) and **`egglog`** (multi-sorted/Datalog relational rules, Phase 4 expansion to 120+). Extracts minimal-cost forms and emits rewrite justification traces for Lean 4. | `egg`, `egglog`, `smallvec` | MIT |
| **`proofoven-solver`** | Tier 0 pure-Rust solver engine: `QF_BV` CDCL SAT+LRAT first (Phase 3b), then `QF_UFLIA`/`QF_LRA`/`QF_FF` (Phase 4). Default Cargo features also bundle permissive MIT `CaDiCaL` + `HiGHS` (`default = ["bundled-cadical", "bundled-highs"]`; `--no-default-features` yields a 100% pure-Rust build). | `proofoven-ir`, `smallvec` *(default features: `rustsat`/`cadical`, `good_lp`/`highs`)* | MIT / Apache-2.0 |
| **`proofoven-estimators`** | Tier 0 clean-room pure-Rust concrete bit-security estimator replacing default Python/Sage IPC for `lattice-estimator` & `CryptographicEstimators` (Core-SVP, Dual/Hybrid, MQ/SD/LPN, GNFS, Pollard-$\rho$, Shor/Grover/BHT). | `proofoven-ir`, `serde` | MIT / Apache-2.0 |
| **`proofoven-lattice`** | Tier 0 clean-room pure-Rust lattice reduction suite (`L²` / recursive LLL / BKZ / Babai CVP / Coppersmith) replacing default `flatter`/`fplll` IPC. | `proofoven-ir`, `num-bigint`, `crypto-bigint` | MIT / Apache-2.0 |
| **`proofoven-prover`** | Interactive & automated game-hopping engine: state-separating package composition, syntactic equivalence checks, hybrid arguments, lazy-sampling/ROM rewrites, concrete advantage accounting, proof-obligation generation. | `proofoven-ir`, `proofoven-rewrite`, `proofoven-estimators`, `proofoven-solver` | MIT / Apache-2.0 |
| **`proofoven-cryptanalysis`** | Automated attack & complexity search: ARX/S-box differential/linear trails, active S-box MILP (**`good_lp` + `HiGHS`**, bundled default), CNF/cardinality encodings (**`rustsat` + `CaDiCaL`**, bundled default), pure-Rust **`proofoven-solver`**, pure-Rust **`proofoven-lattice`** HNP/Coppersmith, Tier 0 clean-room **Horn-Clause + stateful MSR engine** (Phase 5; Tamarin/ProVerif used strictly in dev/CI as benchmarks), and optional Tier-2 IPC adapters (**`@pack/smt`**: `Z3`/`cvc5`/`Bitwuzla`; **`@pack/groebner`**: `msolve`; **`@pack/sieving`**: `G6K`). | `proofoven-ir`, `proofoven-eval`, `proofoven-solver`, `proofoven-lattice`, `proofoven-estimators`, `rustsat`, `good_lp`, `highs`, `tokio` (IPC), `serde_json` | MIT / Apache-2.0 *(optional Tier-2 packs strictly IPC)* |
| **`proofoven-lean-bridge`** | Emits clean, human-readable **Lean 4** + sliced **`Mathlib4`** proof certificates targeting **`ProofOven.Kernel`** (`StatePkg` / `GradedComp` / `PRHL`, primary) with optional **`VCVio`**, **`SampCert`**, **`CompPoly`**, & **`ArkLib`** bridges. Manages persistent Lean 4 worker process (LSP/JSON-RPC), precompiled `.olean` incremental caching (`@pack/lean`), proof-check status parsing, **Tier 0** `cook --to rust --certify` translation validation, and optional **Tier 2** `@pack/verify-rust` (`Charon`+`Aeneas`, `--verify-aeneas`). | `serde_json`, `tokio`, `blake3` (cache keys), `tempfile` | MIT / Apache-2.0 |
| **`proofoven-latex`** | Deterministic LaTeX exporter: Cryptocode-style game-hop sequences, reduction pseudocode, security-bound theorem statements, parameter-sweep tables, and PGFPlots/TikZ complexity curves derived directly from verified IR & evaluation artifacts. | `tera` or typed AST printer | MIT / Apache-2.0 |
| **`proofoven-gui-core`** | Shared stateful orchestration engine powering desktop/Tauri/web/IDE clients: owns the `salsa::Database`, background job scheduler, cancellation tokens, live ring-buffer trace subscription, diffing, provenance manifest, and LSP server adapter. | `salsa`, `crossbeam-channel`, `tower-lsp`, `tokio`, `tracing` | MIT / Apache-2.0 |
| **`proofoven-cli`** | Rich terminal CLI & interactive TUI workbench (`oven` / `proofoven` alias — see [`cli-plan.md`](cli-plan.md)): `compile`, flagship `bake` (`BAKED`/`PAR-BAKED`/`UNDERBAKED`/`BURNT (WEAK)`/`BURNT`/`RAW`), `cook` (`--to latex\|bin\|rust\|lean`), **`pantry`** (`install`/`i`, `remove`/`rm`, `list`/`ls`, `update`/`up`, `search`, `audit`, `vendor`, `publish`), `roast`, `eval`, `repl`, `bigo`, `check`, `fmt`, `lint`, `sweep`, `trace`, `attack`/`burn`, `estimate`, `latex`, `test`, `mutate`, `audit-axioms`, `bench`, `exotic-scorecard`, `doctor`, `workers`, `studio`. | `clap`, `clap_complete`, `ratatui`, `crossterm`, `miette`, `ariadne`, `indicatif`, `console`, `owo-colors`, `comfy-table` | MIT / Apache-2.0 |
| **`proofoven-jit`** *(optional, #14)* | Strictly opt-in (`--features jit`, **never default, never active in `oven bake`**) Cranelift W^X leaf JIT compiling pure numeric/`BitWordIR` functions with loop-backedge fuel checks and 16 MiB cap. | `cranelift-jit`, `cranelift-module`, `cranelift-frontend` *(opt-in only)* | Apache-2.0 WITH LLVM-exception |

### 1.3 Workspace Manifest Skeleton (`Cargo.toml`)

```toml
[workspace]
resolver = "2"
members = [
    "crates/proofoven-syntax",
    "crates/proofoven-ir",
    "crates/proofoven-eval",
    "crates/proofoven-rewrite",
    "crates/proofoven-solver",
    "crates/proofoven-estimators",
    "crates/proofoven-lattice",
    "crates/proofoven-prover",
    "crates/proofoven-cryptanalysis",
    "crates/proofoven-lean-bridge",
    "crates/proofoven-latex",
    "crates/proofoven-gui-core",
    "crates/proofoven-cli",
    # Optional feature-gated crate (#14, enabled only via --features jit):
    # "crates/proofoven-jit",
]

# In proofoven-cli / proofoven-solver Cargo.toml:
# [features]
# default = ["bundled-cadical", "bundled-highs"]   # MIT permissive; --no-default-features = 100% pure Rust
# bundled-cadical = ["dep:rustsat-cadical"]
# bundled-highs = ["good_lp/highs"]
# jit = ["dep:proofoven-jit"]                      # strictly opt-in, never active in `oven bake`

[workspace.package]
edition = "2024"
license = "MIT OR Apache-2.0"
rust-version = "1.85"

[workspace.dependencies]
# Core infrastructure
salsa = "0.18"
rayon = "1.10"
pulp = "0.21"
rtrb = "0.3"
crossbeam-channel = "0.5"
blake3 = "1.5"
serde = { version = "1.0", features = ["derive"] }
serde_json = "1.0"
tokio = { version = "1.40", features = ["process", "io-util", "time", "rt-multi-thread", "sync"] }

# Rewriting & Solvers (Tier 0 / Tier 1 permissive)
egg = "0.9"
egglog = "0.4"
rustsat = "0.7"
good_lp = { version = "1.10", default-features = false, features = ["highs"] }

# Rich CLI & interactive TUI (Tier 0 permissive)
clap = { version = "4.5", features = ["derive"] }
clap_complete = "4.5"
ratatui = "0.29"
crossterm = "0.28"
miette = { version = "7.4", features = ["fancy"] }
ariadne = "0.5"
indicatif = "0.17"
console = "0.15"
owo-colors = "4.1"
comfy-table = "7.1"

# Crypto stdlib (Tier 0 / Tier 1 permissive)
ark-ff = "0.5"
ark-ec = "0.5"
ark-poly = "0.5"
curve25519-dalek = "4.1"
p256 = "0.13"
ml-kem = "0.2"
libcrux-ml-kem = "0.0.2"
crypto-bigint = "0.6"
num-bigint = "0.4"
```

*(Note: Pin exact latest compatible crate versions at workspace bootstrap and verify via `cargo check` and `cargo deny check`.)*

---

## 2. High-Performance Execution Strategy

### 2.1 SIMD & Rayon Parallelism (Parameter Sweeps & Complexity Runs)

Massive cryptographic experiments (parameter-space sweeps over $(n, q, \sigma, k)$, Monte Carlo distinguishing trials, S-box DDT/LAT computation, exhaustive short-key/small-state trail enumeration) use a **two-level parallelism model**:

1. **Coarse-grained work-stealing (`rayon`):**
   - Parameter grids are flattened into deterministic indexed chunks (`(param_idx, seed_i)` where `seed_i = blake3(master_seed || param_idx)`), guaranteeing reproducible results regardless of thread scheduling.
   - A dedicated `rayon::ThreadPool` is reserved for CPU-bound eval/cryptanalysis sweeps, isolated from the `tokio` async runtime (which handles IPC, LSP, and Lean 4 I/O) and from GUI rendering threads.
   - Dynamic load balancing handles skewed workloads (e.g., solver timeouts or adaptive early-exit distinguishing trials).
2. **Fine-grained vectorization (`pulp` runtime dispatch):**
   - Inner kernels (DDT/LAT Walsh–Hadamard transforms, vectorized XOR/ARX round evaluation, batch modular reductions over small ZK fields, bit-sliced Boolean circuits) are written once generically over `pulp::WithSimd` and dispatched automatically to **AVX-512 / AVX2 / SSE4.2 / NEON** at runtime with a clean scalar fallback — zero compile-time host lock-in.
   - **Data layout:** Struct-of-Arrays (SoA) slab buffers aligned to 64 bytes for cache-line efficiency and zero false sharing across Rayon workers.
3. **Budget & cancellation:**
   - Every sweep loop checks a lock-free `AtomicBool` cancellation flag per chunk boundary (not per element) to stay branch-predictor friendly while keeping UI stop-latency under ~10 ms.

### 2.2 Zero-Copy Trace Ring Buffers

Interactive debugging, attack-trail streaming, and game-execution visualization can produce millions of events per second. Allocating heap `String`s or serializing JSON on the hot path would stall execution.

- **Single-Producer Single-Consumer (SPSC) lock-free ring (`rtrb`):**
  - Each worker thread writes fixed-size, cache-aligned `TraceEvent` POD structs (e.g., 64 bytes: `timestamp_ns`, `worker_id`, `event_kind`, `node_id: InternedId`, `payload: [u8; 40]` inline or offset into an append-only payload arena) directly into a pre-allocated ring buffer using `write_chunk_uninit` — **zero allocations, zero locks, zero copying**.
  - A single aggregator thread drains all worker rings into either (a) a bounded rolling UI snapshot buffer (dropping or downsampling telemetry with explicit drop counters under backpressure — *never* blocking the hot solver/eval loop), or (b) an optional memory-mapped (`.oventrace.arrow` / `.oventrace.jsonl`) binary log for post-hoc replay.
- **Zero-copy IPC payloads (large matrices/traces):**
  - Large lattice bases, SAT DIMACS CNFs, or polynomial systems cross process boundaries via temporary `memfd` / temp-file paths or shared-memory segments rather than piping gigabytes of JSON over stdio.

### 2.3 Incremental Caching (`salsa`-Style Query Engine + Content-Addressed Disk Cache)

Following `rust-analyzer`'s architecture, every syntactic, type-checking, rewriting, proof-obligation, and solver artifact is modeled as a **pure, memoized query** in `proofoven-ir` / `proofoven-gui-core`:

```text
SourceFile (input)
  └── parse_cst(file)                     [proofoven-syntax]
        └── lower_to_ir(file)             [proofoven-ir]
              ├── typecheck_module(mod)   [proofoven-ir]
              ├── rewrite_game(game)      [proofoven-rewrite: egg/egglog]
              ├── check_hop(g_i, g_j)     [proofoven-prover]
              │     └── solve_obligation(hash)  [L1 Salsa + L2 Disk Cache]
              ├── emit_lean_file(proof)   [proofoven-lean-bridge]
              │     └── verify_lean(hash)       [L2 Disk Cache + persistent Lean worker]
              └── export_latex(doc)       [proofoven-latex]
```

- **L1 — In-memory `salsa` DB:** Recomputes only affected downstream queries on every keystroke (early cutoff via structural equality on canonical IR).
- **L2 — Content-addressed disk cache (`~/.cache/proofoven/` or workspace `.proofoven/cache/`):**
  - Key = `BLAKE3(canonical_query_bytes || solver_id || solver_version || flags || seed || timeout_ms)`.
  - Stores solver verdicts (`SAT`/`UNSAT`/`UNKNOWN`), witnesses/models, proof certificates, lattice-estimator JSON, Lean `.olean` digests, and wall-clock telemetry.
  - Makes CI re-runs and team collaboration near-instant (optional read-only shared cache).
- **Determinism discipline:** Queries that hit non-deterministic solvers or randomized Monte Carlo runs MUST include the explicit PRNG seed and engine version in their cache key, and record full provenance metadata (`engine`, `version`, `flags`, `seed`, `exit_status`, `stdout_digest`).

### 2.4 Optional GPU Execution Backend (`proofoven-eval` — Phase 3–5, Feature-Gated)

For massively data-parallel cryptographic workloads (10×–100× faster on GPU than CPU), `proofoven-eval` supports optional GPU acceleration scoped either to the **entire program** (`--device auto|cpu|gpu` on `oven roast`, `sweep`, `eval`, `bench`, `attack`, `cook --to bin`) or to **individual subroutines / protocols / benchmarks** inside `.oven` via a zero-semantic placement hint (`@device(gpu)` on any `fn`/`protocol`/`module`, or `time(..., device = gpu)` in `bench`).

To capture ~95% of real-world GPU crypto speedups without bloating the core compiler with a general Turing-complete `.oven`-to-GPU compiler, GPU support is split into two clean, opt-in tiers:

1. **Tier A — GPU-Accelerated Stdlib Kernels (Phase 3–4 · Zero Language Changes):**
   - Optional GPU implementations behind `proofoven-eval`'s existing primitive traits for high-parallelism bottlenecks: **MSM** (Groth16/PLONK/Bulletproofs), **NTT/FFT** polynomial transforms (PQC/FHE/STARKs), **batch group exponentiation** (large-set `PSI` / `PSI-CA` / `PSI-SUM`), **Poseidon2/BLAKE3 Merkle hashing**, **Pollard-$\rho$/BSGS DLOG search**, and **FHE/TFHE** batched bootstrapping.
   - **Portable Default:** Rust-native **`wgpu`** (`MIT OR Apache-2.0`, targeting Apple Metal, Vulkan, and DX12).
   - **Optional High-Throughput NVIDIA Backend:** Feature-gated **`cudarc` / `icicle`** CUDA backend (or isolated Tier-2 worker where license-appropriate).
2. **Tier B — Pure `BitWordIR` & Parallel Comprehension Offload (Phase 4–5 · `wgpu` / WGSL):**
   - Compiles *only* pure, fixed-width, branch-free SSA **`BitWordIR`** functions (AES-CTR, ChaCha20, DES, SPECK, PRESENT, S-boxes, ARX) and pure parallel comprehensions (`[f(x) | x in xs]`) to portable **WGSL compute shaders** via `wgpu`.
   - Supercharges massive Monte Carlo distinguishers (`oven sweep --runs 10_000_000 --device gpu`) and bitsliced cryptanalysis without attempting to compile stateful `while` loops or dynamic `Map`/`Set` protocols onto GPU.

**Safety, Fallback & Zero-Soundness-Risk Contract:**
- **Graceful CPU Fallback:** Inherently sequential or dynamic code (VDF squaring, CBC, stateful `while` loops) and machines without a supported GPU transparently execute on CPU `rayon` + `pulp` SIMD (emitting `W_GPU_FALLBACK_CPU` only when `@device(gpu)` or `--device gpu` was explicitly requested).
- **Zero Proof-Soundness Impact:** `@device(...)` is stripped during Lean 4 lowering; formal proofs always run over canonical `TypedIR` → Lean 4, and every GPU kernel is differentially tested bit-for-bit against CPU `proofoven-eval` in Module 08 CI.

### 2.5 Safety-First VM, Native Codegen & Optional JIT Optimization Plan

To beat interpreted peers (Python) by **5×–25×** and match/beat hand-written native Rust **without introducing memory leaks, undefined behavior, or proof-soundness risks**, runtime optimization proceeds in three strictly gated stages:

#### Non-Negotiable Safety Invariants
1. **`#![forbid(unsafe_code)]` across core compiler & VM crates:** `proofoven-syntax`, `proofoven-ir`, `proofoven-eval`, `proofoven-prover`, and `oven cook --to rust` generated code strictly forbid `unsafe` (no custom raw-pointer NaN-boxing or *unsafe raw-pointer* arenas). **Safe `Vec`-backed index/slab arenas** (zero cyclic `Rc<RefCell<_>>`) are explicitly endorsed under `#![forbid(unsafe_code)]`.
2. **Structurally Acyclic Values (Zero Reference-Cycle Leaks):** `Value` forbids interior mutability (`RefCell`/`Mutex`) and captures immutable snapshots via copy-on-write (`Arc`). Because no value can hold a mutable reference back to itself, reference cycles are impossible and all heap values drop deterministically on scope exit.
3. **Hard Resource & Fuel Budgets:** Call depth, loop step count, heap allocation count, pure LUT memory, and optional JIT code cache enforce explicit caps (`max_steps`, `max_call_depth`, `max_heap_values`, `max_jit_bytes`), failing cleanly with structured diagnostics instead of OOM or stack overflow.
4. **Zero Impact on Formal Soundness:** Runtime optimizations live strictly below `proofoven-eval` / `oven cook --to bin`; `oven bake` always checks canonical `TypedIR` → `egg` → Lean 4.

#### Three Staged Optimization Tiers + Domain-Specific Crypto Passes
- **Stage A — 100% Safe Rust Fast VM, Zero-Alloc EC & Lazy Startup (`#![forbid(unsafe_code)]` — Shipped in `431c77d`):**
  1. **Lazy stdlib initialization** (`OnceLock` / on-demand namespace materialization).
  2. **Copy-on-Write (`Arc<Value>`)** inside `VmVal` for `List`, `Bytes`, `Matrix`, and `Str` (O(1) refcount copy on `LoadLocal`, `Arc::make_mut` on mutation — zero deep clones, zero cycles).
  3. **Compact safe `VmVal` (16 B) & `Op` (16 B)** with inline `i64` fast path (`Box<i128>` cold path) and fused local/immediate ops.
  4. **Pure finite-domain LUT synthesis (`fn(Byte) -> Byte`):** Statically proven pure, bounded functions memoized lazily into `[Option<u8>; 256]` (disabled whenever `@constant_time` is annotated; 64 KiB global LUT cap).
  5. **Zero-alloc stack-limb EC fields (`stdlib/crypto.rs`):** Montgomery `[u64; 4]` P-256 and radix-$2^{51}$ `[u64; 5]` Ed25519/Ristretto255 with fixed-base tables (expanded to `arkworks`/`curve25519-dalek`/`p256`/`ml-kem`/`libcrux` in Phase 3a).
- **Stage B — Safe Native Rust Transpilation in `oven cook --to rust / bin` (`#![forbid(unsafe_code)]` — Shipped in `8f10835`):**
  - Lower `BitWordIR` and statically typed functions directly into standalone `#![forbid(unsafe_code)]` Rust (`rust_codegen.rs`) compiled with `rustc -O`, falling back to `proofoven-eval` for dynamic/protocol code.
- **Phase 3a–4 Domain-Specific Crypto Passes (Beating Naive Native Rust):**
  - **`egg`-driven algebraic pre-codegen pass (Phase 3a):** Run a bounded algebraic simplification pass on `BitWordIR` before bytecode/`cook --to rust` emission to cancel redundant masks, rounds, and constants using existing verified rewrite rules.
  - **`pulp` SIMD bitslicing + `rayon` sweeps (Phase 3a–3b):** Auto-vectorize DDT/LAT Walsh–Hadamard transforms, batch symmetric ciphers, and pure comprehensions across AVX2/AVX-512/NEON lanes.
  - **Optional `wgpu` GPU kernels (Phase 3b–4):** Tier-A stdlib MSM/NTT/batch-exp/Merkle kernels (Phase 3b) and Tier-B WGSL `BitWordIR` sweeps (Phase 4), see §2.4.
- **Stage C — Optional Isolated Cranelift JIT (`proofoven-jit` — Deferred / Opt-In Only):**
  - Strictly separate, feature-gated crate (`--features jit`, disabled during `oven bake` and untrusted runs), deferred until a CPU-bound workload inside `oven roast`/`sweep` outgrows Stage A + `pulp` SIMD + `cook --to bin`. *(Cranelift AOT is skipped in favor of `rust_codegen.rs` + `rustc -O`.)*

#### Mandatory Safety & Verification Gates (Required Before Merging Any Stage)
1. **Bit-for-Bit Differential Equivalence:** `AST eval == Fast VM == cook --to bin == JIT` across `tests/phase01`, `tests/phase02_ergonomics`, and all benchmark workloads.
2. **Leak & UB Verification:** `cargo miri test` on pure VM/stdlib unit suites + Linux ASAN/LSAN (`-Zsanitizer=address`) or `valgrind --leak-check=full` on 100k-iteration stress, session create/drop, recursion, and error-unwind loops proving **0 bytes lost** and flat RSS.
3. **Constant-Time Hygiene:** Stdlib primitives (`std.crypto.AES`, `std.ec.P256`, `SHA256`) remain backed by constant-time RustCrypto crates; LUT synthesis is strictly forbidden on `@constant_time` functions.
4. **Throughput & Startup Benchmarks:** Measure both CLI wall time (W1–W5) and larger-batch throughput (1,000× AES / 1,000× P-256) alongside CPU ms and peak RSS.

---

## 3. Clean FFI / IPC Isolation for External Engines

External engines vary wildly in language, crash risk, memory behavior, and license. ProofOven enforces a **strict boundary policy**:

| Engine | Language | License | Integration Mode | Transport & Protocol | Why This Mode |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`proofoven-solver`** | Rust | MIT / Apache-2.0 | Direct Cargo dep | In-process Rust API | Tier 0 pure-Rust `QF_BV` CDCL SAT+LRAT (Phase 3b), then `QF_UFLIA`/`QF_LRA`/`QF_FF` (Phase 4). |
| **`proofoven-estimators`** | Rust | MIT / Apache-2.0 | Direct Cargo dep | In-process Rust API | Tier 0 pure-Rust concrete estimator replacing default Python/Sage IPC for `lattice-estimator` & `CryptographicEstimators`. |
| **`proofoven-lattice`** | Rust | MIT / Apache-2.0 | Direct Cargo dep | In-process Rust API | Tier 0 pure-Rust `L²` / recursive LLL / BKZ / Babai CVP / Coppersmith replacing default `flatter`/`fplll` IPC. |
| **`egg` / `egglog`** | Rust | MIT | Direct Cargo dep | In-process Rust API | Safe, pure Rust, permissive, sub-ms latency. |
| **`rustsat` + `CaDiCaL`** | Rust + C++ | MIT | Default-bundled Cargo feature (`bundled-cadical`) | `rustsat` trait (incremental IPASIR) | Compiled into default `oven` binary; `--no-default-features` yields a 100% pure-Rust build. |
| **`HiGHS` (`good_lp`)** | Rust + C++ | MIT | Default-bundled Cargo feature (`bundled-highs`) | `good_lp` / C API; MPS fallback for SCIP/Gurobi | Compiled into default `oven` binary; `--no-default-features` yields a 100% pure-Rust build. |
| **`Bitwuzla` (`@pack/smt`)** | C++ / C | MIT | **Optional Tier-2 IPC Pack** | Persistent SMT-LIB 2.6 over stdio (or JSON-RPC framing) | Installed via `oven pantry install @pack/smt`; hard OS `kill()` timeouts on runaway bit-blasting. |
| **`Z3` (`@pack/smt`)** | C++ | MIT | **Optional Tier-2 IPC Pack** | Persistent SMT-LIB 2.6 (`(set-option :produce-models true)`) | Installed via `oven pantry install @pack/smt`; zero global-state contention across parallel queries. |
| **`cvc5` (`@pack/smt`)** | C++ | BSD-3-Clause | **Optional Tier-2 IPC Pack** | Persistent SMT-LIB 2.6 + proof output file (Alethe/LFSC) | Installed via `oven pantry install @pack/smt`; captures verifiable proof certificates (`QF_FF` / `lean-smt`). |
| **`Kissat`** | C | MIT | Subprocess (batch) | Temp DIMACS CNF file → stdout verdict + model | Non-incremental one-shot solver; file input avoids pipe deadlocks. |
| **`Lean 4` (+ `VCVio`/`SampCert`/`CompPoly`/`ArkLib`)** | Lean 4 / C++ | Apache-2.0 | **Persistent Subprocess (`@pack/lean`)** | Lean 4 LSP / JSON-RPC (`lake env lean --server`) | Preserves warm `.olean` state & Mathlib4 imports in RAM across incremental proof edits. |
| **`msolve` (`@pack/groebner`)** | C (OpenMP) | **GPL-2.0+** | **Optional Tier-2 IPC Pack** | Temp `.ms` polynomial system file → JSON result | **Strict GPL isolation** + OpenMP thread pinning & crash containment (`oven pantry install @pack/groebner`). |
| **`G6K` (`@pack/sieving`)** | C++ / Python | **GPL-2.0+** | **Optional Tier-2 IPC Pack** | Supervised JSON-RPC worker | **Strict GPL isolation** for $\beta > 60$ lattice sieving (`oven pantry install @pack/sieving`). |
| **`CLAASP`** | Python / Sage | **GPL-3.0** | **Isolated IPC Subprocess** | Versioned JSON-RPC worker in user's external venv/conda | **Strict GPL isolation** + avoids bundling heavy Sage/Python runtime. |
| **`FLINT`** | C | **LGPL-3.0+** | **Isolated IPC Subprocess** *(opt-in dynamic worker)* | Binary/JSON-RPC worker | **License isolation**; optional fast path for polynomial/number-theory heavy tasks. |
| **`CADO-NFS`** | C / C++ / Py | **LGPL-2.1+** | Batch Subprocess | Workdir + parameter files + progress log tailing | Long-running distributed jobs; naturally file/checkpoint based. |
| **`MP-SPDZ`** | C++ / Python | LGPL-3.0 | Subprocess (batch) | Generated `.mpc` script → metrics/log JSON | **License isolation** + heavy runtime footprint. |

> **No User-Facing Tamarin / ProVerif Runtime IPC:** ProofOven builds a **Tier 0 clean-room Rust Horn-Clause + stateful MSR symbolic engine** (`proofoven-cryptanalysis::proto_falsify`, Phase 5: Horn-clause first, then stateful MSR). `Tamarin` and `ProVerif` are **not** runtime IPC backends—they are used **strictly in dev/CI** as differential accuracy & speed benchmarks.

### 3.1 Worker Supervisor Contract

All subprocess engines implement a single Rust trait in `proofoven-cryptanalysis` / `proofoven-lean-bridge`:

```rust
pub trait ExternalEngine: Send + Sync {
    fn id(&self) -> EngineId;
    fn probe_version(&self) -> Result<EngineVersion, EngineError>;
    fn capabilities(&self) -> EngineCapabilities;
    fn execute(&self, req: &EngineRequest, ctx: &ExecContext) -> Result<EngineResponse, EngineError>;
}
```

**Guaranteed supervisor invariants (`ExecContext`):**
1. **Hard timeouts & clean cancellation:** SIGTERM grace period (e.g., 250 ms) → SIGKILL (Windows: Job Object termination) so no zombie solver processes linger.
2. **Resource caps:** OS rlimits / process memory watchdog (`RLIMIT_AS` or polling RSS) + explicit thread pinning (`OMP_NUM_THREADS`, solver `-t` flags) to prevent oversubscription against Rayon.
3. **Structured provenance envelope:** Every `EngineResponse` attaches `engine_id`, `version`, `binary_sha256` (cached per session), `args`, `seed`, `wall_time_ms`, `peak_rss_kb`, and `cache_hit: bool`.
4. **Warm-pool recycling:** Expensive runtimes (`Lean 4`, `lattice-estimator`/Sage, `Z3`/`Bitwuzla` incremental sessions) stay alive in a bounded pool and auto-recycle on crash, RSS threshold exceeded, or dirty state.
5. **Zero shell interpolation:** Always invoke via `tokio::process::Command::arg(...)` directly with argv arrays and minimal sanitized environment variables.

---

## 4. Dual `cook --to rust` Verification Strategy (Tier 0 `--certify` + Tier 2 `@pack/verify-rust`)

Beyond proving abstract game-based security in `ProofOven.Kernel`/`VCVio`, ProofOven supports a **dual spec-to-verified-implementation workflow**:
- **Tier 0 — `oven cook --to rust --certify`:** Direct safe Rust codegen (`#![forbid(unsafe_code)]`) paired with Lean 4 **translation validation** for ProofOven-generated code (zero external Rust-verification toolchain required).
- **Tier 2 — `@pack/verify-rust` (`--verify-aeneas`):** Optional isolated pack bundling **Charon + Aeneas** (primary) and optionally **hax** (secondary) for auditing **external / hand-written Rust crates**.

```mermaid
flowchart LR
    SPEC["ProofOven Spec<br/>(proofoven-ir)"]
    CG["Rust Codegen<br/>(Aeneas-clean pure subset)"]
    CHARON["Charon<br/>(Rust → LLBC IR)"]
    AENEAS["Aeneas<br/>(LLBC → pure Lean 4)"]
    LEAN["Lean 4 + Mathlib4 + VCVio<br/>(Equivalence Proof: impl ≡ spec)"]
    OPT["Optional hax backend<br/>(F* / ProVerif checks)"]

    SPEC --> CG
    CG --> CHARON
    CHARON --> AENEAS
    AENEAS --> LEAN
    SPEC -. "VCVio spec theorem" .-> LEAN
    CG -. "optional secret-indep / protocol" .-> OPT
```

### 4.1 Generated-Code Constraints (Aeneas-Safe Subset)

To guarantee high success rates through Charon → Aeneas → Lean 4, ProofOven's Rust emitter enforces:
- **No `unsafe`, no raw pointers, no interior mutability (`RefCell`/`Mutex`), no trait-object dynamic dispatch.**
- **Pure value-returning or `&mut`-borrowed state transitions** with clear ownership lifetimes (maps directly to pure Lean 4 functions without heap encodings).
- **Explicit checked/wrapping integer arithmetic** (`wrapping_add`, `checked_sub`, explicit limb arrays) matching ProofOven IR bitvector semantics exactly.
- **No hidden global state or panicking indexing** — bounds are preserved via fixed-size arrays or validated slice helpers accompanied by generated precondition lemmas.
- **Clean separation from performance shims:** Verified functional core crate (`<scheme>-verified-core`) stays `no_std`, zero-dependency, and Aeneas-checked; SIMD/FFI wrappers live in a separate adapter crate tested differentially against the verified core.

---

## 5. Build-vs-Reuse Decision Matrix

| ProofOven Capability | Strategy | Built In-House (Rust) | Reused / Wrapped Open-Source |
| :--- | :--- | :--- | :--- |
| **Crypto DSL, Parser & Typed IR** | **Build** | `proofoven-syntax`, `proofoven-ir` (domain-native syntax for games, adversaries, advantages, cost models) | `logos`, `rowan`/`chumsky`, `salsa`, `blake3` |
| **Incremental IDE/CLI Reactivity** | **Reuse** | Query graph schema & cache keys | `salsa`, `tower-lsp`, `tokio` |
| **Concrete Evaluation & Parameter Sweeps** | **Hybrid** | `proofoven-eval` sweep scheduler, SoA kernels, `rtrb` zero-copy trace buffer, pure `BitWordIR` → WGSL shader emitter (Phase 4–5) | `rayon`, `pulp`, `wgpu` *(opt. GPU: Metal/Vulkan/DX12)*, `cudarc`/`icicle` *(opt. CUDA)*, `arkworks`, `curve25519-dalek`, `plonky3`, `ml-kem`, `libcrux`, `crypto-bigint`, `num-bigint` |
| **Algebraic & Game-Hop Rewriting** | **Reuse + Extend** | Crypto domain rewrite rules, cost functions, justification logger | **`egg`**, **`egglog`** |
| **Game-Based Proof Logic & Reduction Engine** | **Build** | `proofoven-prover` (hybrid planner, advantage ledger, interactive UX) | **`Lean 4` + `Mathlib4` + `VCVio`** as certified kernel |
| **SMT / SAT / MILP Solving** | **Reuse / Wrap** | Crypto-specific encoders (ARX, S-box, active S-box, division property, trail extraction) | **`rustsat`**, **`CaDiCaL`**, **`Kissat`**, **`Bitwuzla`**, **`Z3`**, **`cvc5`**, **`good_lp` + `HiGHS`** *(opt: SCIP/Gurobi)* |
| **Lattice Concrete Security Estimation** | **Build** | **`proofoven-estimators`** (Core-SVP, Dual/Hybrid, MQ/SD/LPN) + **`proofoven-lattice`** (`L²`/LLL/BKZ/Babai CVP/Coppersmith) | Optional **`@pack/sieving`** (`G6K`, $\beta>60$) |
| **Algebraic / Gröbner / Number-Theory Attacks** | **Wrap** | Problem encoders for Poseidon/Rescue/Anemoi & RSA/DLP instances | **`@pack/groebner`** (`msolve`), `FLINT`, `CADO-NFS`, `CLAASP` (IPC) |
| **Protocol-Level Symbolic Checks** | **Build** | **Tier 0 clean-room Rust Horn-Clause + stateful MSR engine** (Phase 5) | *`Tamarin` / `ProVerif` used strictly in dev/CI as differential benchmarks (no runtime IPC)* |
| **Rust Code Verification** | **Dual** | **Tier 0** `cook --to rust --certify` (direct Rust + Lean 4 translation validation) | **Tier 2** `@pack/verify-rust` (`Charon` + `Aeneas`, `--verify-aeneas`) for external crates |
| **LaTeX Paper & Plot Generation** | **Build** | `proofoven-latex` (direct emission from verified IR/bounds/sweeps) | Standard `cryptocode` / `pgfplots` output templates |

---

## 6. Licensing Compatibility & Isolation Analysis

ProofOven's core workspace is dual-licensed **`MIT OR Apache-2.0`** (standard idiomatic Rust ecosystem license), enabling academic, open-source, *and* commercial adoption without copyleft contamination.

### 6.1 License Tiers & Rules

| Tier | Licenses | Allowed Linking / Distribution | Engines in This Tier |
| :--- | :--- | :--- | :--- |
| **Green (Permissive Core)** | `MIT`, `Apache-2.0`, `BSD-3-Clause`, `BSD-2-Clause`, `ISC`, `Unicode-3.0`, `Zlib` | Static linking, direct Cargo dependencies, freely redistributed with attribution (`ACKNOWLEDGMENTS.md` / `THIRD_PARTY_NOTICES/`). | All 13 core ProofOven crates (plus optional `proofoven-jit`), `clap`, `ratatui`, `crossterm`, `miette`, `ariadne`, `indicatif`, `owo-colors`, `comfy-table`, `Lean 4`, `Mathlib4`, `VCVio`, `SampCert`, `CompPoly`, `ArkLib`, `Aeneas`/`Charon`, `hax`, `arkworks`, `halo2`, `plonky3`, `curve25519-dalek`, `p256`, `ml-kem`, `libcrux-ml-kem`, `crypto-bigint`, `num-bigint`, `egg`, `egglog`, `rustsat`, `CaDiCaL` (bundled default), `HiGHS` / `good_lp` (bundled default), `Kissat`, `Z3`/`Bitwuzla`/`cvc5` (`@pack/smt`), `rayon`, `pulp`, `rtrb`, `salsa`, `wgpu` *(opt. GPU feature)*, `SCIP` (v8.0.3+). |
| **Yellow (Source-Available / Patent Nuance)** | `BSD-3-Clause-Clear` | **Do not enable in default builds.** Gate behind an explicit non-default Cargo feature (`--features fhe-tfhe`) with clear documentation warning. | `tfhe-rs` (patent license consideration for commercial deployment). |
| **Orange (Weak Copyleft — LGPL)** | `LGPL-2.1+`, `LGPL-3.0`, `LGPL-3.0-only`, `LGPL-3.0+` | **Never statically link into default core binaries.** Communicate exclusively over **separate executable subprocess / IPC** (JSON-RPC, stdio, temp files). Users install via external package manager or optional clearly separated plugin pack. | `lattice-estimator`, `flatter`, `fplll`, `FLINT`, `CADO-NFS`, `MP-SPDZ`, `rug` (GMP/MPFR/MPC), `malachite` (skipped). |
| **Red (Strong Copyleft — GPL)** | `GPL-2.0+`, `GPL-3.0`, `GPL-3.0+` | **Strict process & distribution separation.** ProofOven core NEVER links, vendors, or imports GPL source. Invoked strictly as an **externally installed user binary** over IPC/CLI (like an editor invoking `gcc` or `git`). | `CLAASP`, `msolve`, `SageMath`, `ProVerif`, `Tamarin`, `Verifpal` (skipped). |
| **Grey (Proprietary / Commercial)** | Commercial EULA | **Bring-your-own-license only.** ProofOven exports standard `.mps`/`.lp` files and invokes user-installed CLI; zero proprietary SDKs bundled. | `Gurobi`. |
| **Review Required** | Dual/transitioned/academic (`EasyCrypt`: MIT vs. CeCILL-C in `easycrypt.opam`; `YAARX`: CC/academic) | Verify exact pinned-commit `LICENSE` file before wrapping; default to external subprocess invocation. | `EasyCrypt`, `qrhl-tool`, `YAARX` (formulas re-implemented from papers, no code copied). |

### 6.2 Automated CI Enforcement (`deny.toml`), `ACKNOWLEDGMENTS.md` & Zero-Friction Distribution (`ProofOven.kitchen` / `oven pantry`)

#### Canonical Project Manifest (`ProofOven.kitchen` + `proofoven.lock`)
Every `.oven` workspace is anchored by **`ProofOven.kitchen`** (a `.kitchen` config file using clean TOML syntax, pinned deterministically by `proofoven.lock` using BLAKE3 digests). Every section has sensible defaults so a minimal manifest needs only `[project]`, while CLI flags always override profile and manifest defaults (`CLI flags > --profile > ProofOven.kitchen > defaults`):
```toml
[project]
name = "psi-ca-paper"
version = "0.1.0"
edition = "2026"
level = "L3"                          # Default progressive rigor level (L0..L3)
entry = "src/psi_ca.oven"             # Default entrypoint for `oven roast` / `bake` / `cook`
src_dirs = ["src"]
test_dirs = ["tests"]

[security]
target_bits = 128                     # Threshold below which `oven bake` emits `⚠ BURNT (WEAK)`
metric = "br-fixed"                   # "br-fixed" | "mw-workfactor"
quantum = false                       # Enable QROM / post-quantum checks by default
maxdepth = "2^64"                     # Phase 4 quantum depth cap
strict = false                        # true -> fail on `◐ PAR-BAKED` / open `admit`
falsify_budget_secs = 15              # L1 bounded falsifier time cap

[exec]
seed = "0x50524F4F46"                 # Reproducible RNG seed across collaborators & CI
device = "auto"                       # "auto" | "cpu" | "gpu" (Phase 3-4)
threads = 0                           # 0 = all CPU cores for Rayon `oven sweep`
max_steps = 20_000_000                # Turing-complete loop guard
property_trials = 1_000               # Default trials for inline `property` blocks
allow_io_dirs = ["vectors/", "data/"] # Sandbox allow-list for `std.io`

[cook.latex]
out_dir = "paper/oven_gen"
style = "cryptocode"                  # "cryptocode" | "algorithm2e" | "tikz"
bib = true                            # Auto-emit `oven_refs.bib` from stdlib citations
strict_camera_ready = false           # true -> reject `\PODraft` / `\POUnverified`

[cook.bin]                            # Phase 2 standalone native CLI executables
out_dir = "target/oven/bin"
release = true

[cook.lean]                           # Phase 2 Lean 4 kernel bundle
out_dir = "target/oven/lean"
kernel_version = "0.1.0"              # Pulls precompiled ProofOven.Kernel .olean bundle

[lint]
deny_warnings = false
ascii_only = true                     # Enforce keyboard-first ASCII on disk
require_domain_sep = true             # Warn on untagged RandomOracle calls
warn_bigo_mismatch = true

[solvers]
timeout_secs = 30
max_memory_mib = 4096
cache = true                          # L2 BLAKE3 disk cache
tier2_packs = []                      # Explicit opt-in for LGPL/GPL IPC packs

[dependencies]
# my_gadgets = { path = "../my_gadgets" }

[profile.camera-ready]                # Activated via `oven bake --profile camera-ready`
level = "L3"
strict = true
deny_warnings = true
strict_camera_ready = true
falsify_budget_secs = 120
```

#### Zero-Friction Toolchain Distribution (`oven pantry`)
To ensure researchers never spend 30 minutes compiling Mathlib or C++ solvers locally:
- **Core Release (`cargo-dist` / Homebrew / Nix):** Ships static `oven` binary with **`default = ["bundled-cadical", "bundled-highs"]`** (MIT permissive; `--no-default-features` yields a 100% pure-Rust build) plus Tier 0 pure-Rust `proofoven-estimators`, `proofoven-lattice`, and (Phase 3b+) `proofoven-solver`.
- **Precompiled `.olean` Cache (`oven pantry install @pack/lean`):** Downloads version-pinned, SHA-256-verified prebuilt `ProofOven.Kernel` `.olean` tarballs directly into `~/.cache/proofoven/oleans/`.
- **Optional Tier-2 Packs (`oven pantry install @pack/smt|@pack/verify-rust|@pack/groebner|@pack/sieving|@pack/lean`):** Installs isolated IPC workers (`Z3`/`cvc5`/`Bitwuzla`, `Charon`+`Aeneas`, `msolve`, `G6K`, precompiled Lean `.olean`s) cleanly outside the default MIT/Apache-2.0 core binary.
- **Root Legal & Attribution Deliverables (Phase 2.5):** Shipped alongside **`deny.toml`** at repo root: **`ACKNOWLEDGMENTS.md`** (credits, upstream papers, peer benchmark tools) and **`THIRD_PARTY_NOTICES/`** (license texts for bundled and optional dependencies).

Add `cargo-deny` to CI on day 1 to guarantee zero accidental copyleft leakage into the core workspace:

```toml
[licenses]
allow = [
    "MIT",
    "Apache-2.0",
    "Apache-2.0 WITH LLVM-exception",
    "BSD-2-Clause",
    "BSD-3-Clause",
    "ISC",
    "Zlib",
    "Unicode-3.0",
]
confidence-threshold = 0.9
private = { ignore = true }

# Explicitly gate Yellow/Orange crates behind optional workspace features
# verified only in dedicated opt-in CI jobs.
```

---

## 7. Phased Implementation Roadmap & Target Milestones (Re-Synced with `ROADMAP.md`)

| Phase (`ROADMAP.md`) | Scope | Key Deliverables & Exit Criteria |
| :--- | :--- | :--- |
| **Phase 2.5 — Safe Runtime, Legal & `oven pantry`** *(Pre-Phase 3)* | `eval` (Stage A/B), `cli`, opt. `proofoven-jit` | `#![forbid(unsafe_code)]` + safe `Vec`-backed slab arenas + lazy `OnceLock` startup; safe Rust transpilation (`cook --to rust / bin`); optional `--features jit` Cranelift leaf JIT (never in `oven bake`); root `ACKNOWLEDGMENTS.md` + `THIRD_PARTY_NOTICES/` + `deny.toml` green; unified **`oven pantry`** CLI verb (`install`/`i`, `remove`/`rm`, `list`/`ls`, `update`/`up`, `search`, `audit`, `vendor`, `publish`). |
| **Phase 3a — Clean-Room Estimators, Lattice & Trails** *(V1.3)* | `estimators`, `lattice`, `cryptanalysis`, `cli` | `default = ["bundled-cadical", "bundled-highs"]` (`--no-default-features` = 100% pure Rust); Tier 0 pure-Rust **`proofoven-estimators`** (Core-SVP, Dual/Hybrid, MQ/SD/LPN) & **`proofoven-lattice`** (`L²`/LLL/BKZ/Babai CVP/Coppersmith); `HiGHS` search → `CaDiCaL` SAT/LRAT Lean 4 `MinTrailActiveSBoxes` certs; `oven attack`/`burn` + `oven estimate --synthesize-params --plot`. |
| **Phase 3b — `proofoven-solver` (`QF_BV`), CEGIS & GPU Tier-A** *(V1.5)* | `solver`, `prover`, `lean-bridge`, `eval` | Pure-Rust **`proofoven-solver`** (`QF_BV` CDCL SAT+LRAT); optional **`@pack/smt`** (`Z3`/`cvc5`/`Bitwuzla`) IPC pack; `Picus` ZK under-constraint & ROS detectors; CEGIS simulator synthesis; `VCVio`/`SampCert`/`CompPoly`/`ArkLib` bridges; Tier-A GPU stdlib kernels (`wgpu`/opt. CUDA). |
| **Phase 4 — Studio, `egglog` 120+, Solver Theories & QROM** *(V2.0)* | `rewrite`, `solver`, `gui-core`, `cli` | **`egglog` 33 → 65 → 120+ rule rollout** (1-to-1 `@[proofoven_rewrite_sound]` lock); `proofoven-solver` extended to `QF_UFLIA`/`QF_LRA`/`QF_FF`; Tier-B GPU `BitWordIR` offload; QROM Layer-1; Tauri 2 `oven studio` + `oven kernel` + cross-tool `oven bench --workloads` (Tamarin/ProVerif in dev/CI only). |
| **Phase 5 — Clean-Room Horn/MSR, Dual Rust Verification & Registry** *(V3.0+)* | `cryptanalysis`, `lean-bridge`, `cli` | Tier 0 clean-room Rust **Horn-Clause + stateful MSR symbolic engine** (Horn first, then MSR); optional `@pack/groebner` (`msolve`) & `@pack/sieving` (`G6K`); **Tier 0** `cook --to rust --certify` + **Tier 2** `@pack/verify-rust` (`Charon`+`Aeneas`, `--verify-aeneas`); `oven pantry publish\|audit\|vendor` (`SecSemVer` registry). |

### Target Performance & Reliability Benchmarks
- **Incremental edit → diagnostic latency:** < 50 ms (p95) via Salsa early cutoff.
- **Zero-copy trace ingestion:** ≥ 5M events/sec sustained per worker without heap allocation on hot path.
- **Solver crash containment:** 100% of OOM/SIGSEGV/timeout faults in external engines caught cleanly with zero host CLI/GUI crashes and partial results preserved.
- **License purity:** 0 GPL/LGPL dependencies in `cargo tree --no-default-features` of the core binary.
