# ProofOven Module 6 — Rust Runtime & External Engines Architecture Plan

> **Companion Documents:**  
> - [cli-plan.md](cli-plan.md) — Detailed specification of the rich **`oven` (`proofoven`) CLI & `ratatui` TUI workbench**, `oven compile`, `oven bake` (`BAKED` / `PAR-BAKED` / `UNDERBAKED` / `BURNT (WEAK)` / `BURNT` / `RAW`) forensics, complete command taxonomy, exit codes, and phased timeline.  
> - [web-tooling-report.md](web-tooling-report.md) — Full 49+ tool catalog, URLs, licenses, and Reuse/Wrap/Benchmark/Skip verdicts.  
> **Goal:** Deliver a blazing-fast, incremental, permissively licensed Rust core (`MIT OR Apache-2.0`) that cleanly orchestrates external SMT/SAT/MILP/CAS/lattice solvers and Lean 4 (`VCVio`) proof checking with strong process/licensing isolation and a rich daily-driver CLI/TUI experience.

---

## 1. Rust Workspace & Crate Architecture

ProofOven is organized as a single Cargo workspace (`resolver = "2"`, Rust 2021/2024 edition) split into **10 core crates** plus a lightweight out-of-process worker protocol. Every crate boundary enforces strict layering: syntax & IR carry zero solver dependencies; GUI & CLI are thin frontends over `proofoven-gui-core` / query APIs.

### 1.1 Dependency DAG

```mermaid
flowchart TD
    SYN["proofoven-syntax<br/>(Lexer, Parser, CST/AST, Spans)"]
    IR["proofoven-ir<br/>(Typed SSA/ANF IR, Salsa DB schema, Cost/Advantage types)"]
    EVAL["proofoven-eval<br/>(SIMD/Rayon sweeps, Zero-copy trace ring buffer, Rust stdlib)"]
    REW["proofoven-rewrite<br/>(egg/egglog e-graphs, canonicalization, proof-producing rewrites)"]
    PROVER["proofoven-prover<br/>(Game-hop planner, reduction checker, advantage bounds)"]
    CA["proofoven-cryptanalysis<br/>(SAT/SMT/MILP encoders, lattice/algebraic IPC workers)"]
    LEAN["proofoven-lean-bridge<br/>(VCVio codegen, Lean 4 IPC, Aeneas/hax pipeline)"]
    LATEX["proofoven-latex<br/>(Paper-ready LaTeX games, pseudocode, tables, TikZ/plots)"]
    GUICORE["proofoven-gui-core<br/>(Salsa host, LSP/RPC state, streaming trace views, cancellation)"]
    CLI["proofoven-cli (`oven`)<br/>(Rich CLI & ratatui TUI: compile, roast, bake, cook, trace, attack, CI)"]

    IR --> SYN
    EVAL --> IR
    REW --> IR
    PROVER --> IR
    PROVER --> REW
    CA --> IR
    CA --> EVAL
    LEAN --> IR
    LEAN --> PROVER
    LATEX --> IR
    LATEX --> PROVER
    LATEX --> CA
    GUICORE --> SYN
    GUICORE --> IR
    GUICORE --> EVAL
    GUICORE --> REW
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
| **`proofoven-eval`** | Fast concrete execution, Monte Carlo distinguishing experiments, SIMD/Rayon parameter sweeps, executable stdlib (`arkworks`, `curve25519-dalek`, `plonky3`, `ml-kem`, `libcrux`), zero-copy trace ring buffer. | `rayon`, `pulp`, `rtrb`, `ark-ff`, `ark-ec`, `ark-poly`, `curve25519-dalek`, `ml-kem`, `libcrux-ml-kem`, `crypto-bigint`, `num-bigint` *(optional: `plonky3`, `halo2`, `tfhe-rs`)* | MIT / Apache-2.0 / BSD-3 *(opt: BSD-3-Clear)* |
| **`proofoven-rewrite`** | Equality saturation & algebraic/game-hop simplification using **`egg`** (classic fast rewrites) and **`egglog`** (multi-sorted/Datalog relational rules). Extracts minimal-cost forms and emits rewrite justification traces for Lean 4. | `egg`, `egglog`, `smallvec` | MIT |
| **`proofoven-prover`** | Interactive & automated game-hopping engine: state-separating package composition, syntactic equivalence checks, hybrid arguments, lazy-sampling/ROM rewrites, concrete advantage accounting, proof-obligation generation. | `proofoven-ir`, `proofoven-rewrite`, `rustsat` *(optional solver dispatch trait)* | MIT / Apache-2.0 |
| **`proofoven-cryptanalysis`** | Automated attack & complexity search: ARX/S-box differential/linear trails, active S-box MILP (**`good_lp` + `HiGHS`**), CNF/cardinality encodings (**`rustsat` + `CaDiCaL`/`Kissat`**), BV-SMT trail search (**`Bitwuzla`**, **`Z3`**, **`cvc5`**), IPC adapters for **`lattice-estimator`**, **`flatter`**, **`fplll`**, **`msolve`**, **`CLAASP`**, **`FLINT`**, **`CADO-NFS`**. | `rustsat`, `good_lp`, `highs`, `tokio` (IPC), `serde_json` *(isolated optional FFI/IPC backends)* | MIT / Apache-2.0 *(external LGPL/GPL strictly IPC)* |
| **`proofoven-lean-bridge`** | Emits clean, human-readable **Lean 4** + sliced **`Mathlib4`** proof certificates targeting **`ProofOven.Kernel`** (`StatePkg` / `GradedComp`, primary) with optional **`VCVio`** bidirectional interop (`OracleComp`, `simulateQ`, `evalDist`). Manages persistent Lean 4 worker process (LSP/JSON-RPC), precompiled `.olean` incremental caching, proof-check status parsing, and optional **`Aeneas`/`Charon`** (or **`hax`**) Rust-code verification pipeline. | `serde_json`, `tokio`, `blake3` (cache keys), `tempfile` | MIT / Apache-2.0 |
| **`proofoven-latex`** | Deterministic LaTeX exporter: Cryptocode-style game-hop sequences, reduction pseudocode, security-bound theorem statements, parameter-sweep tables, and PGFPlots/TikZ complexity curves derived directly from verified IR & evaluation artifacts. | `tera` or typed AST printer | MIT / Apache-2.0 |
| **`proofoven-gui-core`** | Shared stateful orchestration engine powering desktop/Tauri/web/IDE clients: owns the `salsa::Database`, background job scheduler, cancellation tokens, live ring-buffer trace subscription, diffing, provenance manifest, and LSP server adapter. | `salsa`, `crossbeam-channel`, `tower-lsp`, `tokio`, `tracing` | MIT / Apache-2.0 |
| **`proofoven-cli`** | Rich terminal CLI & interactive TUI workbench (`oven` / `proofoven` alias — see [`cli-plan.md`](cli-plan.md)): `compile`, flagship `bake` (`BAKED`/`PAR-BAKED`/`UNDERBAKED`/`BURNT (WEAK)`/`BURNT`/`RAW` with hop autopsy, assumption-mismatch diagnostics & repair recipes), `cook` (`--to latex\|bin\|rust\|lean`), `roast`, `eval`, `repl`, `bigo`, `check`, `fmt`, `lint`, `sweep`, `trace`, `attack`/`burn`, `estimate`, `latex`, `test`, `mutate`, `audit-axioms`, `bench`, `exotic-scorecard`, `doctor`, `workers`, `studio`. TrueColor cards, Braille plots, `--tui` mode, and CI JSON/SARIF exit codes. | `clap`, `clap_complete`, `ratatui`, `crossterm`, `miette`, `ariadne`, `indicatif`, `console`, `owo-colors`, `comfy-table` | MIT / Apache-2.0 |

### 1.3 Workspace Manifest Skeleton (`Cargo.toml`)

```toml
[workspace]
resolver = "2"
members = [
    "crates/proofoven-syntax",
    "crates/proofoven-ir",
    "crates/proofoven-eval",
    "crates/proofoven-rewrite",
    "crates/proofoven-prover",
    "crates/proofoven-cryptanalysis",
    "crates/proofoven-lean-bridge",
    "crates/proofoven-latex",
    "crates/proofoven-gui-core",
    "crates/proofoven-cli",
]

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

# Crypto stdlib (Tier 0 permissive)
ark-ff = "0.5"
ark-ec = "0.5"
ark-poly = "0.5"
curve25519-dalek = "4.1"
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
   - Optional GPU implementations behind `proofoven-eval`'s existing primitive traits for high-parallelism bottlenecks: **MSM** (Groth16/PLONK/Bulletproofs), **NTT/FFT** polynomial transforms (PQC/FHE/STARKs), **batch group exponentiation** (large-set `I-PSI-CA`), **Poseidon2/BLAKE3 Merkle hashing**, **Pollard-$\rho$/BSGS DLOG search**, and **FHE/TFHE** batched bootstrapping.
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
1. **`#![forbid(unsafe_code)]` across core compiler & VM crates:** `proofoven-syntax`, `proofoven-ir`, `proofoven-eval`, `proofoven-prover`, and `oven cook --to rust` generated code strictly forbid `unsafe` (no custom raw-pointer NaN-boxing or hand-rolled arenas).
2. **Structurally Acyclic Values (Zero Reference-Cycle Leaks):** `Value` forbids interior mutability (`RefCell`/`Mutex`) and captures immutable snapshots via copy-on-write (`Arc`). Because no value can hold a mutable reference back to itself, reference cycles are impossible and all heap values drop deterministically on scope exit.
3. **Hard Resource & Fuel Budgets:** Call depth, loop step count, heap allocation count, pure LUT memory, and optional JIT code cache enforce explicit caps (`max_steps`, `max_call_depth`, `max_heap_values`, `max_jit_bytes`), failing cleanly with structured diagnostics instead of OOM or stack overflow.
4. **Zero Impact on Formal Soundness:** Runtime optimizations live strictly below `proofoven-eval` / `oven cook --to bin`; `oven bake` always checks canonical `TypedIR` → `egg` → Lean 4.

#### Three Staged Optimization Tiers
- **Stage A — 100% Safe Rust Fast VM & Lazy Startup (`#![forbid(unsafe_code)]`):**
  1. **Lazy stdlib initialization** (`OnceLock` / on-demand namespace materialization) to cut CLI startup floor from `~10 ms` to `~3–4 ms`.
  2. **Copy-on-Write (`Arc<Vec<Value>>` / `Arc<[u8]>`)** for `List`, `Bytes`, `Matrix`, and `Str` (O(1) refcount copy on `LoadLocal`, `Arc::make_mut` on mutation — zero deep clones, zero cycles).
  3. **Compact safe `VmVal` (16 B)** with inline `i64` fast path (`Box<i128>` cold path), compact `Copy` opcodes, and fused local/immediate ops (`AddLocalImm`, `ShlLocalImm`, `AndLocalImm`, `XorLocalLocal`, `ForRangeStep`).
  4. **Bounded leaf-function bytecode inlining** (`<= 24` ops, depth `<= 2`, growth `<= 2×`) and **protocol round-loop lowering to the VM** (eliminating AST-walker overhead on multi-round protocols).
  5. **Opt-in pure finite-domain LUT synthesis (`fn(Byte) -> Byte`):** Only for statically proven pure, bounded functions (disabled whenever `@constant_time` is annotated; 256 B cap per function with bounded global LUT budget).
- **Stage B — Safe Native Rust Transpilation in `oven cook --to rust / bin` (`#![forbid(unsafe_code)]`):**
  - Lower `BitWordIR` and statically typed functions directly into safe, idiomatic Rust (`u8`, `u64`, `[u8; 16]`, checked or provably-in-bounds loops, zero `unsafe`) compiled with `rustc --release`, falling back to `proofoven-eval` only for dynamic/protocol features not yet lowered. Achieves full native Rust speed (`~3.4 ms`, `~1.9 MiB` RSS) with zero W^X executable-memory surface.
- **Stage C — Optional Isolated Cranelift JIT (`proofoven-jit` feature-gated crate):**
  - Strictly separate, opt-in crate (disabled during `oven bake` and untrusted runs). Uses `cranelift-jit`'s audited W^X allocator exclusively; compiles only pure numeric/`BitWordIR` leaf functions with injected loop-backedge fuel checks, a hard code-memory cap (e.g., 16 MiB), deterministic `JITModule` drop cleanup, and transparent fallback to Stage A VM on overflow/unsupported ops.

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
| **`egg` / `egglog`** | Rust | MIT | Direct Cargo dep | In-process Rust API | Safe, pure Rust, permissive, sub-ms latency. |
| **`rustsat` + `CaDiCaL`** | Rust + C++ | MIT | Optional Cargo FFI *or* worker | `rustsat` trait (incremental IPASIR) | Needs fast incremental assumption solving; permissive MIT; bounded memory via solver limits. |
| **`HiGHS` (`good_lp`)** | Rust + C++ | MIT | Optional Cargo FFI *or* worker | `good_lp` / C API; MPS fallback for SCIP/Gurobi | Permissive MIT; strong thread safety per model; MPS export cleanly supports external SCIP/Gurobi. |
| **`Bitwuzla`** | C++ / C | MIT | **Supervised Worker Process** *(opt-in FFI)* | Persistent SMT-LIB 2.6 over stdio (or JSON-RPC framing) | Protects host IDE/CLI from C++ OOM/aborts, enforces hard OS `kill()` timeouts on runaway bit-blasting. |
| **`Z3`** | C++ | MIT | **Supervised Worker Process** *(opt-in FFI)* | Persistent SMT-LIB 2.6 (`(set-option :produce-models true)`) | Easy hard-timeout enforcement, zero global-state contention across parallel queries. |
| **`cvc5`** | C++ | BSD-3-Clause | **Supervised Worker Process** | Persistent SMT-LIB 2.6 + proof output file (Alethe/LFSC) | Isolates memory spikes, avoids accidental optional-GPL linkage, captures verifiable proof certificates. |
| **`Kissat`** | C | MIT | Subprocess (batch) | Temp DIMACS CNF file → stdout verdict + model | Non-incremental one-shot solver; file input avoids pipe deadlocks. |
| **`Lean 4` (+ `VCVio`)** | Lean 4 / C++ | Apache-2.0 | **Persistent Subprocess** | Lean 4 LSP / JSON-RPC (`lake env lean --server`) | Preserves warm `.olean` state & Mathlib4 imports in RAM across incremental proof edits. |
| **`flatter`** | C++ | **LGPL-3.0** | **Isolated IPC Subprocess** | CLI / stdio lattice matrix format (or temp file) | **License isolation** + hard memory/timeout control. |
| **`fplll`** | C++ | **LGPL-2.1+** | **Isolated IPC Subprocess** | Thin worker CLI / matrix JSON | **License isolation** + avoids linking GMP/MPFR into core binary. |
| **`lattice-estimator`** | Python / Sage | **LGPL-3.0+** | **Isolated IPC Subprocess** | Persistent Python worker over length-prefixed JSON-RPC (`stdin`/`stdout`) | **License isolation** + amortizes slow SageMath startup (~2–5 s) across dozens of queries. |
| **`msolve`** | C (OpenMP) | **GPL-2.0+** | **Isolated IPC Subprocess** | Temp `.ms` polynomial system file → JSON result | **Strict GPL isolation** + OpenMP thread pinning & crash containment. |
| **`CLAASP`** | Python / Sage | **GPL-3.0** | **Isolated IPC Subprocess** | Versioned JSON-RPC worker in user's external venv/conda | **Strict GPL isolation** + avoids bundling heavy Sage/Python runtime. |
| **`FLINT`** | C | **LGPL-3.0+** | **Isolated IPC Subprocess** *(opt-in dynamic worker)* | Binary/JSON-RPC worker | **License isolation**; optional fast path for polynomial/number-theory heavy tasks. |
| **`CADO-NFS`** | C / C++ / Py | **LGPL-2.1+** | Batch Subprocess | Workdir + parameter files + progress log tailing | Long-running distributed jobs; naturally file/checkpoint based. |
| **`ProVerif` / `Tamarin` / `CryptoVerif`** | OCaml / Haskell | GPL / CeCILL-B | Subprocess (batch) | Generated `.pv` / `.spthy` / `.cv` file → structured stdout parse | **Strict GPL isolation** (ProVerif/Tamarin) + crash/timeout containment. |
| **`MP-SPDZ`** | C++ / Python | LGPL-3.0 | Subprocess (batch) | Generated `.mpc` script → metrics/log JSON | **License isolation** + heavy runtime footprint. |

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

## 4. Optional Rust Codegen + `Aeneas` Verification Workflow

Beyond proving abstract game-based security in `VCVio`, ProofOven supports an optional **spec-to-verified-implementation** workflow that keeps generated Rust code inside the formally verifiable subset accepted by **Charon + Aeneas** (primary) and optionally **hax** (secondary).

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
| **Lattice Concrete Security Estimation** | **Wrap** | Fast asymptotic screening sweeps + structured caching/comparison UI | **`lattice-estimator`** (Sage IPC), **`flatter`**, **`fplll`** |
| **Algebraic / Gröbner / Number-Theory Attacks** | **Wrap** | Problem encoders for Poseidon/Rescue/Anemoi & RSA/DLP instances | **`msolve`**, **`FLINT`**, **`CADO-NFS`**, **`CLAASP`** (IPC) |
| **Protocol-Level Symbolic / Computational Checks** | **Wrap** | IR-to-model emitters & counterexample trace importer | **`ProVerif`**, **`Tamarin`**, **`CryptoVerif`** (opt. IPC) |
| **Rust Code Verification** | **Reuse / Wrap** | Aeneas-safe Rust emitter + equivalence stub generator | **`Charon` + `Aeneas`** (primary), **`hax`** (optional) |
| **LaTeX Paper & Plot Generation** | **Build** | `proofoven-latex` (direct emission from verified IR/bounds/sweeps) | Standard `cryptocode` / `pgfplots` output templates |

---

## 6. Licensing Compatibility & Isolation Analysis

ProofOven's core workspace is dual-licensed **`MIT OR Apache-2.0`** (standard idiomatic Rust ecosystem license), enabling academic, open-source, *and* commercial adoption without copyleft contamination.

### 6.1 License Tiers & Rules

| Tier | Licenses | Allowed Linking / Distribution | Engines in This Tier |
| :--- | :--- | :--- | :--- |
| **Green (Permissive Core)** | `MIT`, `Apache-2.0`, `BSD-3-Clause`, `BSD-2-Clause`, `ISC`, `Unicode-3.0`, `Zlib` | Static linking, direct Cargo dependencies, freely redistributed with attribution (`NOTICE` / `LICENSE`). | All 10 ProofOven crates, `clap`, `ratatui`, `crossterm`, `miette`, `ariadne`, `indicatif`, `owo-colors`, `comfy-table`, `Lean 4`, `Mathlib4`, `VCVio`, `Aeneas`/`Charon`, `hax`, `arkworks`, `halo2`, `plonky3`, `curve25519-dalek`, `ml-kem`, `libcrux`, `crypto-bigint`, `num-bigint`, `egg`, `egglog`, `rustsat`, `Z3`, `Bitwuzla`, `cvc5` *(built without GPL optional deps)*, `CaDiCaL`, `Kissat`, `HiGHS`, `good_lp`, `rayon`, `pulp`, `rtrb`, `salsa`, `wgpu` *(opt. GPU feature)*, `SCIP` (v8.0.3+), `CryptoVerif` (CeCILL-B — BSD-like; verify notices). |
| **Yellow (Source-Available / Patent Nuance)** | `BSD-3-Clause-Clear` | **Do not enable in default builds.** Gate behind an explicit non-default Cargo feature (`--features fhe-tfhe`) with clear documentation warning. | `tfhe-rs` (patent license consideration for commercial deployment). |
| **Orange (Weak Copyleft — LGPL)** | `LGPL-2.1+`, `LGPL-3.0`, `LGPL-3.0-only`, `LGPL-3.0+` | **Never statically link into default core binaries.** Communicate exclusively over **separate executable subprocess / IPC** (JSON-RPC, stdio, temp files). Users install via external package manager or optional clearly separated plugin pack. | `lattice-estimator`, `flatter`, `fplll`, `FLINT`, `CADO-NFS`, `MP-SPDZ`, `rug` (GMP/MPFR/MPC), `malachite` (skipped). |
| **Red (Strong Copyleft — GPL)** | `GPL-2.0+`, `GPL-3.0`, `GPL-3.0+` | **Strict process & distribution separation.** ProofOven core NEVER links, vendors, or imports GPL source. Invoked strictly as an **externally installed user binary** over IPC/CLI (like an editor invoking `gcc` or `git`). | `CLAASP`, `msolve`, `SageMath`, `ProVerif`, `Tamarin`, `Verifpal` (skipped). |
| **Grey (Proprietary / Commercial)** | Commercial EULA | **Bring-your-own-license only.** ProofOven exports standard `.mps`/`.lp` files and invokes user-installed CLI; zero proprietary SDKs bundled. | `Gurobi`. |
| **Review Required** | Dual/transitioned/academic (`EasyCrypt`: MIT vs. CeCILL-C in `easycrypt.opam`; `YAARX`: CC/academic) | Verify exact pinned-commit `LICENSE` file before wrapping; default to external subprocess invocation. | `EasyCrypt`, `qrhl-tool`, `YAARX` (formulas re-implemented from papers, no code copied). |

### 6.2 Automated CI Enforcement (`deny.toml`) & Zero-Friction Distribution (`ProofOven.kitchen` / `oven toolchain`)

#### Canonical Project Manifest (`ProofOven.kitchen` + `proofoven.lock`)
Every `.oven` workspace is anchored by **`ProofOven.kitchen`** (a `.kitchen` config file using clean TOML syntax, pinned deterministically by `proofoven.lock` using BLAKE3 digests). Every section has sensible defaults so a minimal manifest needs only `[project]`, while CLI flags always override profile and manifest defaults (`CLI flags > --profile > ProofOven.kitchen > defaults`):
```toml
[project]
name = "ipsica-paper"
version = "0.1.0"
edition = "2026"
level = "L3"                          # Default progressive rigor level (L0..L3)
entry = "src/ipsica_e.oven"           # Default entrypoint for `oven roast` / `bake` / `cook`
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

#### Zero-Friction Toolchain Distribution
To ensure researchers never spend 30 minutes compiling Mathlib or C++ solvers locally:
- **Core Release (`cargo-dist` / Homebrew / Nix):** Ships static `oven` binary + bundled Tier-1 permissive solvers (`Z3`, `Bitwuzla`, `CaDiCaL`, `HiGHS`).
- **Precompiled `.olean` Cache (`oven toolchain install core-oleans`):** Downloads version-pinned, SHA-256-verified prebuilt `ProofOven.Kernel` `.olean` tarballs directly into `~/.cache/proofoven/oleans/`.
- **Optional Tier-2 Packs (`oven toolchain install pqc|cryptanalysis|latex` or Devcontainer/Docker):** Installs isolated LGPL/GPL/Sage workers (`flatter`, `fplll`, `msolve`, `lattice-estimator`, `tectonic`) cleanly outside the MIT/Apache-2.0 core binary.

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

## 7. Phased Implementation Roadmap & Target Milestones

| Phase | Scope | Key Deliverables & Exit Criteria |
| :--- | :--- | :--- |
| **Phase 1 — Core Spine & Rich CLI Foundation** | `syntax`, `ir`, `eval`, `cli` | Salsa DB active; AST → typed IR; `oven init`/`compile`/`check`/`roast`/`sweep`/`trace` with rich `miette`/`comfy-table`/`indicatif` output & initial `ratatui` trace TUI; Rayon + `pulp` sweep benchmarked; `rtrb` trace ring buffer working; `arkworks`/`curve25519-dalek`/`ml-kem` stdlib eval green; `cargo deny check` passing. |
| **Phase 2 — Rewriting, Bytecode VM, Solver Portfolio & `oven bake` / `attack`** | `eval` (Bytecode VM), `rewrite`, `cryptanalysis` (Tier 1), `cli` | **Slot-indexed Bytecode VM + unboxed `u8`/`u64` `BitWordIR` fast path** + opt-in lazy `PartyView` tracing in `proofoven-eval` (closing the from-scratch `W1`/`W2` loop gap recorded in `benchmarks/phase01_cross_tool/RESULTS.md` by 10×–30×); `egg`/`egglog` canonicalization passes; `rustsat`+`CaDiCaL`, `good_lp`+`HiGHS`, `Bitwuzla` & `Z3` supervised workers with L2 BLAKE3 disk cache; `oven bake` L1–L2 falsification & `🔥 BURNT` forensics reports (hop autopsy, witness replay, repair recipe) + `oven attack`/`burn` trails matching `CryptoSMT`/`CASCADA` benchmarks. |
| **Phase 3 — Proofs, Lean 4 Bridge & Full `oven bake` Verdicts** | `prover`, `lean-bridge`, `latex`, `cli` | Full `oven bake` L3 (`✓ BAKED` / `◐ PAR-BAKED` / `◔ UNDERBAKED` / `⚠ BURNT (WEAK)` / `🔥 BURNT`) + `oven bake --tui` interactive Game-Hop DAG & hop diff viewer; persistent Lean 4 LSP worker; end-to-end emitted `VCVio`/reactive proof checks clean in Lean 4 + Mathlib4; `oven latex --check` zero-drift export; JSON/SARIF CI outputs. |
| **Phase 4 — External IPC Packs, Verification Bridge & Studio Handoff** | `cryptanalysis` (Tier 2), `Aeneas`, `gui-core`, `cli` | Warm Python/Sage IPC worker for `lattice-estimator` (`oven estimate --synthesize-params --plot` Braille bit-security curves); `flatter`/`fplll`/`msolve`/`CLAASP` optional plugin adapters with full provenance (`oven workers`); `oven compile --emit rust --verify-aeneas` Charon + `Aeneas` demo; `proofoven-gui-core` streaming traces & LSP diagnostics + `oven studio` handoff. |

### Target Performance & Reliability Benchmarks
- **Incremental edit → diagnostic latency:** < 50 ms (p95) via Salsa early cutoff.
- **Zero-copy trace ingestion:** ≥ 5M events/sec sustained per worker without heap allocation on hot path.
- **Solver crash containment:** 100% of OOM/SIGSEGV/timeout faults in external engines caught cleanly with zero host CLI/GUI crashes and partial results preserved.
- **License purity:** 0 GPL/LGPL dependencies in `cargo tree --no-default-features` of the core binary.
